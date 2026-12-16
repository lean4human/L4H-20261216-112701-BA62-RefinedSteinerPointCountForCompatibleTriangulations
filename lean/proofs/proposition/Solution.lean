import Target
import NestedMesh

private theorem CompatibleTriangulations.relabel {I : Type} {p q : I → CTPoint} (h : ctCompatible p q)
    (e : I ≃ I) : ctCompatible (p ∘ e) (q ∘ e) := by
  obtain ⟨T,hp,hq⟩ := h
  let faces : Set (Set I) := {U | e '' U ∈ T}
  have transport {r : I → CTPoint}
      (hm : ctMesh r (convexHull ℝ (Set.range r)) T) :
      ctMesh (r ∘ e) (convexHull ℝ (Set.range (r ∘ e))) faces := by
    obtain ⟨hinj,htri,hverts,hreg,hint⟩ := hm
    have harea (U : Set I) : ctArea (r ∘ e) U = ctArea r (e '' U) := by
      exact congrArg (convexHull ℝ) (Set.image_image r e U).symm
    have hreg' : Set.range (r ∘ e) = Set.range r := by
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
    refine ⟨hinj.comp e.injective, ?_, ?_, ?_, ?_⟩
    · intro U hU
      obtain ⟨a,b,c,habc,hd⟩ := htri (e '' U) hU
      refine ⟨e.symm a, e.symm b, e.symm c, ?_, by simpa using hd⟩
      apply Set.image_injective.mpr e.injective
      simpa using habc
    · intro i
      obtain ⟨U,hU,hi⟩ := hverts (e i)
      refine ⟨e ⁻¹' U, ?_, hi⟩
      change e '' (e ⁻¹' U) ∈ T
      rwa [Set.image_preimage_eq _ e.surjective]
    · intro x
      rw [hreg', hreg]
      simp only [harea]
      constructor
      · rintro ⟨U,hU,hx⟩
        refine ⟨e ⁻¹' U, ?_, ?_⟩
        · change e '' (e ⁻¹' U) ∈ T
          rwa [Set.image_preimage_eq _ e.surjective]
        · rwa [Set.image_preimage_eq _ e.surjective]
      · rintro ⟨U,hU,hx⟩
        exact ⟨e '' U,hU,hx⟩
    · intro S hS U hU
      simp only [harea, Set.image_inter e.injective]
      exact hint _ hS _ hU
  exact ⟨faces, transport hp, transport hq⟩

private theorem CompatibleTriangulations.strictly_sortable {n : ℕ} (p : Fin n → CTPoint) (hp : Function.Injective p) :
    ∃ t : ℝ, ∃ e : Equiv.Perm (Fin n),
      StrictMono (fun i ↦ (ExteriorFanGeometry.shear t (p (e i))).2) := by
  classical
  obtain ⟨t,ht⟩ := ExteriorFanGeometry.exists_distinct_heights p hp
  let heights := fun i ↦ (ExteriorFanGeometry.shear t (p i)).2
  let e := Tuple.sort heights
  exact ⟨t,e,(Tuple.monotone_sort heights).strictMono_of_injective (ht.comp e.injective)⟩

/-- With exterior auxiliary points permitted, two suffice for any two injective
planar tuples of the same positive size. -/
theorem CompatibleTriangulations.two_suffice {n : ℕ} (p q : Fin (n+1) → CTPoint)
    (hp : Function.Injective p) (hq : Function.Injective q) :
    ∃ (a b : Fin 2 → CTPoint) (f : Equiv.Perm (Fin (n+1) ⊕ Fin 2)),
      ctCompatible (Sum.elim p a) (Sum.elim q b ∘ f) := by
  open ExteriorFanGeometry in
  obtain ⟨t,e,he⟩ := CompatibleTriangulations.strictly_sortable p hp
  obtain ⟨u,d,hd⟩ := CompatibleTriangulations.strictly_sortable q hq
  open ExteriorFanGeometry in
  obtain ⟨A,B,h⟩ := NestedMesh.sorted_compatible (shear t ∘ p ∘ e) (shear u ∘ q ∘ d) he hd
  open ExteriorFanGeometry in
  let a := shear (-t) ∘ A
  open ExteriorFanGeometry in
  let b := shear (-u) ∘ B
  let E := Equiv.sumCongr e (Equiv.refl (Fin 2))
  let D := Equiv.sumCongr d (Equiv.refl (Fin 2))
  have hexpand (s : Fin (n+1) → CTPoint) (k : ℝ) (σ : Equiv.Perm (Fin (n+1)))
      (C : Fin 2 → CTPoint) :
      ExteriorFanGeometry.shear k ∘
          Sum.elim s (ExteriorFanGeometry.shear (-k) ∘ C) ∘ (Equiv.sumCongr σ (Equiv.refl _)) =
        Sum.elim (ExteriorFanGeometry.shear k ∘ s ∘ σ) C := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact (ExteriorFanGeometry.shearEquiv k).right_inv (C i)
  have hraw := ExteriorFanGeometry.compatible_of_sheared (Sum.elim p a ∘ E) (Sum.elim q b ∘ D) t u
    (by
      change ctCompatible
        (ExteriorFanGeometry.shear t ∘ Sum.elim p (ExteriorFanGeometry.shear (-t) ∘ A) ∘ E)
        (ExteriorFanGeometry.shear u ∘ Sum.elim q (ExteriorFanGeometry.shear (-u) ∘ B) ∘ D)
      rwa [hexpand, hexpand])
  refine ⟨a,b,E.symm.trans D,?_⟩
  have hback := CompatibleTriangulations.relabel hraw E.symm
  have hcancel : (Sum.elim p a ∘ E) ∘ E.symm = Sum.elim p a := by
    funext i
    change Sum.elim p a (E (E.symm i)) = _
    rw [E.apply_symm_apply]
  rw [hcancel] at hback
  exact hback

theorem wishpool_solution : wishpool_target_prop := by
  intro n p q hn hp hq _
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨a,b,f,h⟩ := CompatibleTriangulations.two_suffice p q hp.1 hq.1
    exact ⟨2,a,b,f,by omega,h⟩
