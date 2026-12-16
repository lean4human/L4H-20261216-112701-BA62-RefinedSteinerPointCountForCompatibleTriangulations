import Mathlib

namespace TriangleSubdivision

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem mem_triangle {a b c x : V} :
    x ∈ convexHull ℝ {a, b, c} ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
        u • a + v • b + w • c = x := by
  let C : Set V := {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
    u + v + w = 1 ∧ u • a + v • b + w • c = x}
  change x ∈ convexHull ℝ {a, b, c} ↔ x ∈ C
  constructor
  · refine fun hx ↦ convexHull_min ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
    · rintro _ ⟨u, v, w, hu, hv, hw, hsum, rfl⟩ _
        ⟨u', v', w', hu', hv', hw', hsum', rfl⟩ s t hs ht hst
      refine ⟨s*u + t*u', s*v + t*v', s*w + t*w',
        add_nonneg (mul_nonneg hs hu) (mul_nonneg ht hu'),
        add_nonneg (mul_nonneg hs hv) (mul_nonneg ht hv'),
        add_nonneg (mul_nonneg hs hw) (mul_nonneg ht hw'), ?_, ?_⟩
      · linear_combination s * hsum + t * hsum' + hst
      · module
  · rintro ⟨u, v, w, hu, hv, hw, hsum, rfl⟩
    refine mem_convexHull_of_exists_fintype
      (![u, v, w] : Fin 3 → ℝ) (![a, b, c] : Fin 3 → V) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · simpa [Fin.sum_univ_three] using hsum
    · intro i
      fin_cases i <;> simp
    · simp [Fin.sum_univ_three, add_assoc]

/-- One face of the stellar subdivision, chosen by the least barycentric ratio. -/
private theorem triangle_of_min_ratio {a b c p x : V}
    {i j k u v w : ℝ} (hi : 0 < i)
    (hp_sum : i + j + k = 1) (hp : i • a + j • b + k • c = p)
    (hu : 0 ≤ u) (hx_sum : u + v + w = 1) (hx : u • a + v • b + w • c = x)
    (hv : (u/i)*j ≤ v) (hw : (u/i)*k ≤ w) :
    x ∈ convexHull ℝ {p, b, c} := by
  have hi_eq : u/i * i = u := div_mul_cancel₀ u hi.ne'
  refine mem_triangle.mpr ⟨u/i, v - (u/i)*j, w - (u/i)*k,
    div_nonneg hu hi.le, sub_nonneg.mpr hv, sub_nonneg.mpr hw, ?_, ?_⟩
  · linear_combination hx_sum - (u/i)*hp_sum + hi_eq
  · rw [← hp, ← hx]
    conv_rhs => rw [← hi_eq]
    module

/-- An interior point divides a triangle into three closed triangles. -/
theorem triangle_cover {a b c p : V} {i j k : ℝ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hs : i + j + k = 1) (hp : i • a + j • b + k • c = p) :
    convexHull ℝ {a, b, c} =
      convexHull ℝ {p, b, c} ∪ convexHull ℝ {a, p, c} ∪ convexHull ℝ {a, b, p} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨u, v, w, hu, hv, hw, huvw, hxyz⟩ := mem_triangle.mp hx
    obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ :
        (u/i ≤ v/j ∧ u/i ≤ w/k) ∨ (v/j ≤ u/i ∧ v/j ≤ w/k) ∨
          (w/k ≤ u/i ∧ w/k ≤ v/j) := by
      rcases le_total (u/i) (v/j) with h | h
      · rcases le_total (u/i) (w/k) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr (Or.inr ⟨h', h'.trans h⟩)
      · rcases le_total (v/j) (w/k) with h' | h'
        · exact Or.inr (Or.inl ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h'.trans h, h'⟩)
    · exact Set.mem_union_left _ (Set.mem_union_left _
        (triangle_of_min_ratio hi hs hp hu huvw hxyz
          ((le_div_iff₀ hj).mp h₁) ((le_div_iff₀ hk).mp h₂)))
    · have hz : x ∈ convexHull ℝ {p, a, c} :=
        triangle_of_min_ratio hj (by linarith)
          (by simpa [add_comm (i • a) (j • b)] using hp) hv (by linarith)
          (by simpa [add_comm (u • a) (v • b)] using hxyz)
          ((le_div_iff₀ hi).mp h₁) ((le_div_iff₀ hk).mp h₂)
      have heq : ({p, a, c} : Set V) = {a, p, c} := Set.insert_comm _ _ _
      exact Set.mem_union_left _ (Set.mem_union_right _ (heq ▸ hz))
    · have hz : x ∈ convexHull ℝ {p, a, b} :=
        triangle_of_min_ratio hk (by linarith)
          (by simpa [add_assoc, add_comm, add_left_comm] using hp) hw (by linarith)
          (by simpa [add_assoc, add_comm, add_left_comm] using hxyz)
          ((le_div_iff₀ hi).mp h₁) ((le_div_iff₀ hj).mp h₂)
      have heq : ({p, a, b} : Set V) = {a, b, p} := by
        ext z
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      exact Set.mem_union_right _ (heq ▸ hz)
  · have hp' := mem_triangle.mpr ⟨i, j, k, hi.le, hj.le, hk.le, hs, hp⟩
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set V) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set V) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set V) := subset_convexHull ℝ _ (by simp)
    apply Set.union_subset (Set.union_subset _ _) _
    all_goals
      apply convexHull_min _ (convex_convexHull _ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl <;> assumption

end TriangleSubdivision
