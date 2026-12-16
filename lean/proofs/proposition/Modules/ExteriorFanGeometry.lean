import Target
import Mathlib

namespace ExteriorFanGeometry

/-- The shear preserves every signed area in the frozen definition. -/
def shear (t : ℝ) (p : CTPoint) : CTPoint :=
  (p.1, p.2 + t * p.1)

theorem determinant_shear (t : ℝ) (a b c : CTPoint) :
    ctDet (shear t a) (shear t b) (shear t c) = ctDet a b c := by
  simp only [ctDet, shear]
  ring

theorem exists_distinct_heights {I : Type*} [Fintype I] (p : I → CTPoint)
    (hinj : Function.Injective p) :
    ∃ t : ℝ, Function.Injective (fun i ↦ (shear t (p i)).2) := by
  classical
  let banned : Finset ℝ := Finset.univ.image (fun h : I × I ↦
    ((p h.2).2 - (p h.1).2) / ((p h.1).1 - (p h.2).1))
  obtain ⟨t, ht⟩ := Finset.exists_notMem banned
  refine ⟨t, fun i j h ↦ ?_⟩
  by_cases hx : (p i).1 = (p j).1
  · apply hinj
    apply Prod.ext hx
    change (p i).2 + t * (p i).1 = (p j).2 + t * (p j).1 at h
    rw [hx] at h
    exact add_right_cancel h
  · exfalso
    apply ht
    apply Finset.mem_image.mpr
    refine ⟨(i, j), Finset.mem_univ _, ?_⟩
    change ((p j).2 - (p i).2) / ((p i).1 - (p j).1) = t
    rw [div_eq_iff (sub_ne_zero.mpr hx)]
    change (p i).2 + t * (p i).1 = (p j).2 + t * (p j).1 at h
    linarith

/-- Choose both exterior points on prescribed horizontal lines, far enough to
place them on opposite sides of every height-increasing segment. -/
theorem exterior_opposite_sides {I : Type*} [Fintype I] (p : I → CTPoint)
    (bottom top : ℝ) :
    ∃ left right : ℝ, left < right ∧ ∀ i j, (p i).2 < (p j).2 →
      0 < ctDet (p i) (p j) (left, bottom) ∧
        ctDet (p i) (p j) (right, top) < 0 := by
  classical
  let cutoff (y : ℝ) (h : I × I) : ℝ :=
    (p h.1).1 + ((p h.2).1 - (p h.1).1) * (y - (p h.1).2) /
      ((p h.2).2 - (p h.1).2)
  let low := insert 0 (Finset.univ.image (cutoff bottom))
  let high := insert 0 (Finset.univ.image (cutoff top))
  have hl : low.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  have hh : high.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨low.min' hl - 1, high.max' hh + 1, ?_, fun i j hij ↦ ?_⟩
  · have h₁ : low.min' hl ≤ 0 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have h₂ : 0 ≤ high.max' hh := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    linarith
  have hmin : low.min' hl ≤ cutoff bottom (i,j) :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmax : cutoff top (i,j) ≤ high.max' hh :=
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hd : 0 < (p j).2 - (p i).2 := sub_pos.mpr hij
  have hleft : low.min' hl - 1 < cutoff bottom (i,j) := by linarith
  have hright : cutoff top (i,j) < high.max' hh + 1 := by linarith
  change low.min' hl - 1 < (p i).1 + _ / _ at hleft
  change (p i).1 + _ / _ < high.max' hh + 1 at hright
  have hL : low.min' hl - 1 - (p i).1 <
      ((p j).1 - (p i).1) * (bottom - (p i).2) / ((p j).2 - (p i).2) := by
    exact (sub_lt_iff_lt_add').2 hleft
  have hR : ((p j).1 - (p i).1) * (top - (p i).2) / ((p j).2 - (p i).2) <
      high.max' hh + 1 - (p i).1 := by exact (lt_sub_iff_add_lt').2 hright
  have hL' := (lt_div_iff₀ hd).mp hL
  have hR' := (div_lt_iff₀ hd).mp hR
  constructor <;> simp only [ctDet] <;> nlinarith

/-- With two sufficiently distant points at a common height below the data,
each lower point lies in the open triangle associated with every higher point. -/
theorem nested_triangle_weights {I : Type*} [Fintype I] (p : I → CTPoint)
    (bottom : ℝ) (hbottom : ∀ i, bottom < (p i).2) :
    ∃ left right : ℝ, left < right ∧
      (∀ i j, (p i).2 < (p j).2 →
        0 < ctDet (p i) (p j) (left, bottom) ∧
          ctDet (p i) (p j) (right, bottom) < 0) ∧
      ∀ i j, (p i).2 < (p j).2 →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
        a • ((left, bottom) : CTPoint) + b • ((right, bottom) : CTPoint) + c • p j =
          p i := by
  obtain ⟨left, right, hlr, hsides⟩ := exterior_opposite_sides p bottom bottom
  refine ⟨left, right, hlr, hsides, fun i j hij ↦ ?_⟩
  obtain ⟨hL, hR⟩ := hsides i j hij
  let h := (p j).2 - bottom
  let w := right - left
  have hh : 0 < h := sub_pos.mpr (hbottom j)
  have hw : 0 < w := sub_pos.mpr hlr
  let a := -ctDet (p i) (p j) (right, bottom) / (w * h)
  let b := ctDet (p i) (p j) (left, bottom) / (w * h)
  let c := ((p i).2 - bottom) / h
  have hwh : 0 < w * h := mul_pos hw hh
  have hy : (p j).2 - bottom ≠ 0 := hh.ne'
  have hx : right - left ≠ 0 := hw.ne'
  refine ⟨a, b, c, div_pos (neg_pos.mpr hR) hwh, div_pos hL hwh,
    div_pos (sub_pos.mpr (hbottom i)) hh, ?_, ?_⟩
  · dsimp [a, b, c, ctDet, w, h]
    field_simp [hy, hx]
    ring
  · apply Prod.ext
    · change a * left + b * right + c * (p j).1 = (p i).1
      dsimp [a, b, c, ctDet, w, h]
      field_simp [hy, hx]
      ring
    · change a * bottom + b * bottom + c * (p j).2 = (p i).2
      dsimp [a, b, c, ctDet, w, h]
      field_simp [hy, hx]
      ring

def shearEquiv (t : ℝ) : CTPoint ≃ₗ[ℝ] CTPoint where
  toFun := shear t
  invFun := shear (-t)
  left_inv := by intro p; ext <;> simp [shear]
  right_inv := by intro p; ext <;> simp [shear]
  map_add' := by
    intro p q
    ext
    · simp [shear]
    · simp [shear]
      ring
  map_smul' := by
    intro c p
    ext
    · simp [shear]
    · simp [shear]
      ring

private theorem shear_ctArea (t : ℝ) {I : Type} (p : I → CTPoint) (S : Set I) :
    ctArea (shear t ∘ p) S = (shear t) '' ctArea p S := by
  unfold ctArea
  calc
    _ = convexHull ℝ (shear t '' (p '' S)) :=
      congrArg (convexHull ℝ) (Set.image_image (shear t) p S).symm
    _ = _ := ((shearEquiv t).toLinearMap.image_convexHull (p '' S)).symm

theorem mesh_shear (t : ℝ) {I : Type} {p : I → CTPoint} {R : Set CTPoint} {T : Set (Set I)}
    (h : ctMesh p R T) : ctMesh (shear t ∘ p) ((shear t) '' R) T := by
  have hinj : Function.Injective (shear t) := (shearEquiv t).injective
  obtain ⟨hp, htri, hCover, hUnion, hInter⟩ := h
  refine ⟨hinj.comp hp, ?_, hCover, ?_, ?_⟩
  · intro S hS
    obtain ⟨a,b,c,rfl,hdet⟩ := htri S hS
    refine ⟨a,b,c,rfl,?_⟩
    simpa only [Function.comp_apply, determinant_shear] using hdet
  · intro x
    simp only [shear_ctArea]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨S,hS,hyS⟩ := (hUnion y).mp hy
      exact ⟨S,hS,y,hyS,rfl⟩
    · rintro ⟨S,hS,y,hyS,rfl⟩
      exact ⟨y,(hUnion y).mpr ⟨S,hS,hyS⟩,rfl⟩
  · intro S hS U hU
    simp only [shear_ctArea]
    rw [← Set.image_inter hinj, hInter S hS U hU]

theorem compatible_of_sheared {I : Type} (p q : I → CTPoint) (t u : ℝ)
    (h : ctCompatible (shear t ∘ p) (shear u ∘ q)) : ctCompatible p q := by
  obtain ⟨T,hp,hq⟩ := h
  have hleft : shear (-t) ∘ shear t ∘ p = p := by
    funext i
    exact (shearEquiv t).left_inv (p i)
  have hright : shear (-u) ∘ shear u ∘ q = q := by
    funext i
    exact (shearEquiv u).left_inv (q i)
  have area_inv (a : ℝ) (f : I → CTPoint) :
      shear (-a) '' convexHull ℝ (Set.range (shear a ∘ f)) =
        convexHull ℝ (Set.range f) := by
    trans convexHull ℝ (shear (-a) '' Set.range (shear a ∘ f))
    · exact (shearEquiv (-a)).toLinearMap.image_convexHull _
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext i
    exact (shearEquiv a).left_inv (f i)
  exact ⟨T, by simpa only [hleft, area_inv] using mesh_shear (-t) hp,
    by simpa only [hright, area_inv] using mesh_shear (-u) hq⟩

end ExteriorFanGeometry
