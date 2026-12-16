import Target
import Mathlib

namespace SeparatingFaces

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem sum_affine {ι : Type} [Fintype ι]
    (f : V →ᵃ[ℝ] ℝ) (w : ι → ℝ) (z : ι → V) (hw : ∑ i, w i = 1) :
    ∑ i, w i * f (z i) = f (∑ i, w i • z i) := by
  have hm := Finset.univ.map_affineCombination z w hw f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw,
    Finset.affineCombination_eq_linear_combination _ _ _ hw] at hm
  exact hm.symm

private theorem convexHull_on_side {S : Set V} (f : V →ᵃ[ℝ] ℝ)
    (hs : ∀ z ∈ S, 0 ≤ f z) {x : V} (hx : x ∈ convexHull ℝ S) : 0 ≤ f x := by
  obtain ⟨ι, _, w, z, hw, hsum, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hx
  rw [← sum_affine f w z hsum]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hs _ (hz i))

private theorem convexHull_on_boundary {S U : Set V} (f : V →ᵃ[ℝ] ℝ)
    (hs : ∀ z ∈ S, 0 ≤ f z) (hface : ∀ z ∈ S, f z = 0 → z ∈ U)
    {x : V} (hx : x ∈ convexHull ℝ S) (hfx : f x = 0) :
    x ∈ convexHull ℝ (S ∩ U) := by
  classical
  obtain ⟨ι, _, w, z, hw, hsum, hz, hrep⟩ := mem_convexHull_iff_exists_fintype.mp hx
  have hzero : ∑ i, w i * f (z i) = 0 := by
    rw [sum_affine f w z hsum, hrep, hfx]
  have hprod i : w i * f (z i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hw j) (hs _ (hz j)))).mp
      hzero i (Finset.mem_univ i)
  let active := Finset.univ.filter (fun i ↦ w i ≠ 0)
  have hweights : ∑ i ∈ active, w i = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) (by simp)).trans hsum
  have hpoints : ∑ i ∈ active, w i • z i = x := by
    rw [← hrep]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    simp +contextual
  rw [convexHull_eq]
  refine ⟨ι, active, w, z, fun i _ ↦ hw i, hweights, ?_, ?_⟩
  · intro i hi
    have hwi : w i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact ⟨hz i, hface _ (hz i) ((mul_eq_zero.mp (hprod i)).resolve_left hwi)⟩
  · simpa only [Finset.centerMass_eq_of_sum_1 _ _ hweights] using hpoints

theorem convexHull_inter_of_separating_face {S U : Set V} (f : V →ᵃ[ℝ] ℝ)
    (hs : ∀ z ∈ S, 0 ≤ f z) (hu : ∀ z ∈ U, f z ≤ 0)
    (hface : ∀ z ∈ S, f z = 0 → z ∈ U) :
    convexHull ℝ S ∩ convexHull ℝ U = convexHull ℝ (S ∩ U) := by
  apply Set.Subset.antisymm
  · rintro x ⟨hxS, hxU⟩
    have h₁ := convexHull_on_side f hs hxS
    have h₂ := convexHull_on_side (-f) (by simpa using hu) hxU
    apply convexHull_on_boundary f hs hface hxS
    simpa using le_antisymm (by simpa using h₂ : f x ≤ 0) h₁
  · intro x hx
    exact ⟨convexHull_mono Set.inter_subset_left hx, convexHull_mono Set.inter_subset_right hx⟩

noncomputable def side (a b : CTPoint) : CTPoint →ᵃ[ℝ] ℝ where
  toFun := ctDet a b
  linear :=
    (b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ - (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ
  map_vadd' := by
    intro z v
    change ctDet a b (v + z) = (b.1 - a.1) * v.2 - (b.2 - a.2) * v.1 + ctDet a b z
    simp only [ctDet, Prod.fst_add, Prod.snd_add]
    ring

@[simp] theorem side_apply (a b z : CTPoint) : side a b z = ctDet a b z := rfl

theorem area_inter_of_separating_face {I : Type} {p : I → CTPoint} {S U : Set I}
    (hp : Function.Injective p) (f : CTPoint →ᵃ[ℝ] ℝ)
    (hs : ∀ i ∈ S, 0 ≤ f (p i)) (hu : ∀ i ∈ U, f (p i) ≤ 0)
    (hface : ∀ i ∈ S, f (p i) = 0 → i ∈ U) :
    ctArea p S ∩ ctArea p U = ctArea p (S ∩ U) := by
  unfold ctArea
  rw [Set.image_inter hp]
  apply convexHull_inter_of_separating_face f
  · rintro _ ⟨i, hi, rfl⟩
    exact hs i hi
  · rintro _ ⟨i, hi, rfl⟩
    exact hu i hi
  · rintro _ ⟨i, hi, rfl⟩ h
    exact ⟨i, hface i hi h, rfl⟩

end SeparatingFaces
