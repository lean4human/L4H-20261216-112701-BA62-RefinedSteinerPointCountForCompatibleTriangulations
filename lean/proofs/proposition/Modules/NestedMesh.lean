import ExteriorFanGeometry
import SeparatingFaces
import TriangleSubdivision

namespace NestedMesh

open SeparatingFaces TriangleSubdivision

private abbrev Vertex (n : ℕ) := Fin (n + 1) ⊕ Fin 2

private def core {n : ℕ} (j : Fin (n + 1)) : Set (Vertex n) :=
  {Sum.inr 0, Sum.inr 1, Sum.inl j}

private def band {n : ℕ} (r : Fin 2) (i : Fin n) : Set (Vertex n) :=
  {Sum.inr r, Sum.inl i.castSucc, Sum.inl i.succ}

private def faces (n : ℕ) : Set (Set (Vertex n)) :=
  insert (core 0) (Set.range fun ri : Fin 2 × Fin n ↦ band ri.1 ri.2)

private lemma det_rotate (a b c : CTPoint) : ctDet a b c = ctDet b c a := by
  simp only [ctDet]
  ring

private lemma det_swap (a b c : CTPoint) : ctDet a b c = -ctDet a c b := by
  simp only [ctDet]
  ring

private lemma det_self_left (a b : CTPoint) : ctDet a b a = 0 := by simp [ctDet]

private lemma det_self_right (a b : CTPoint) : ctDet a b b = 0 := by
  simp only [ctDet]
  ring

section Sides

variable {n : ℕ} {p : Fin (n + 1) → CTPoint} {left right bottom : ℝ}

private def anchors (left right bottom : ℝ) : Fin 2 → CTPoint :=
  ![(left, bottom), (right, bottom)]

private noncomputable def away (p : Fin (n + 1) → CTPoint) (left right bottom : ℝ)
    (r : Fin 2) (j : Fin (n + 1)) : CTPoint →ᵃ[ℝ] ℝ :=
  if r = 0 then side (left, bottom) (p j) else -side (right, bottom) (p j)

private lemma away_later
    (hsides : ∀ i j, i < j → 0 < ctDet (p i) (p j) (left, bottom) ∧
      ctDet (p i) (p j) (right, bottom) < 0)
    (r : Fin 2) {j k : Fin (n + 1)} (hjk : j < k) :
    0 < away p left right bottom r j (p k) := by
  obtain ⟨hL, hR⟩ := hsides j k hjk
  fin_cases r
  · simpa [away, det_rotate (left, bottom) (p j) (p k)] using hL
  · simpa [away, det_rotate (right, bottom) (p j) (p k)] using hR

private lemma away_earlier
    (hsides : ∀ i j, i < j → 0 < ctDet (p i) (p j) (left, bottom) ∧
      ctDet (p i) (p j) (right, bottom) < 0)
    (r : Fin 2) {j k : Fin (n + 1)} (hkj : k < j) :
    away p left right bottom r j (p k) < 0 := by
  obtain ⟨hL, hR⟩ := hsides k j hkj
  fin_cases r
  · simpa [away, det_swap (left, bottom) (p j) (p k),
      det_rotate (left, bottom) (p k) (p j)] using hL
  · simpa [away, det_swap (right, bottom) (p j) (p k),
      det_rotate (right, bottom) (p k) (p j)] using hR

private lemma away_at (r : Fin 2) (j : Fin (n + 1)) :
    away p left right bottom r j (p j) = 0 := by
  fin_cases r <;> simp [away, det_self_right]

private lemma away_anchor (r : Fin 2) (j : Fin (n + 1)) :
    away p left right bottom r j (anchors left right bottom r) = 0 := by
  fin_cases r <;> simp [away, anchors, det_self_left]

private lemma away_other (hlr : left < right) (hj : bottom < (p j).2)
    {r s : Fin 2} (hrs : r ≠ s) :
    away p left right bottom r j (anchors left right bottom s) < 0 := by
  have hd : 0 < (right - left) * ((p j).2 - bottom) :=
    mul_pos (sub_pos.mpr hlr) (sub_pos.mpr hj)
  have hn : ((p j).2 - bottom) * (left - right) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr hj) (sub_neg.mpr hlr)
  fin_cases r <;> fin_cases s <;> simp_all [away, anchors, ctDet]

private lemma earlier_face_inter
    (hlr : left < right) (hbottom : ∀ i, bottom < (p i).2)
    (hsides : ∀ i j, i < j → 0 < ctDet (p i) (p j) (left, bottom) ∧
      ctDet (p i) (p j) (right, bottom) < 0)
    (hQ : Function.Injective (Sum.elim p (anchors left right bottom)))
    {S : Set (Vertex n)} (r : Fin 2) (i : Fin n)
    (hS : ∀ j : Fin (n + 1), Sum.inl j ∈ S → j ≤ i.castSucc) :
    ctArea (Sum.elim p (anchors left right bottom)) S ∩
      ctArea (Sum.elim p (anchors left right bottom)) (band r i) =
      ctArea (Sum.elim p (anchors left right bottom)) (S ∩ band r i) := by
  let f := away p left right bottom r i.castSucc
  have hdet : ∀ v : Vertex n, v ∈ S →
      f (Sum.elim p (anchors left right bottom) v) ≤ 0 ∧
        (f (Sum.elim p (anchors left right bottom) v) = 0 → v ∈ band r i) := by
    intro v hv
    cases v with
    | inl j =>
      rcases (hS j hv).lt_or_eq with hj | rfl
      · exact ⟨(away_earlier hsides r hj).le, fun hz ↦
          False.elim ((away_earlier hsides r hj).ne hz)⟩
      · exact ⟨(away_at r i.castSucc).le, fun _ ↦ by simp [band]⟩
    | inr s =>
      by_cases hrs : r = s
      · subst s
        exact ⟨(away_anchor r i.castSucc).le, fun _ ↦ by simp [band]⟩
      · exact ⟨(away_other hlr (hbottom i.castSucc) hrs).le, fun hz ↦
          False.elim ((away_other hlr (hbottom i.castSucc) hrs).ne hz)⟩
  apply area_inter_of_separating_face hQ (-f)
  · intro v hv
    simpa using (hdet v hv).1
  · intro v hv
    simp [band] at hv
    rcases hv with rfl | rfl | rfl
    · simp [f, away_anchor]
    · simp [f, away_at]
    · simpa [f] using (away_later hsides r (Fin.castSucc_lt_succ (i := i))).le
  · intro v hv hz
    exact (hdet v hv).2 (by simpa using hz)

private lemma same_band_inter
    (hsides : ∀ i j, i < j → 0 < ctDet (p i) (p j) (left, bottom) ∧
      ctDet (p i) (p j) (right, bottom) < 0)
    (hQ : Function.Injective (Sum.elim p (anchors left right bottom))) (i : Fin n) :
    ctArea (Sum.elim p (anchors left right bottom)) (band 0 i) ∩
      ctArea (Sum.elim p (anchors left right bottom)) (band 1 i) =
      ctArea (Sum.elim p (anchors left right bottom)) (band 0 i ∩ band 1 i) := by
  obtain ⟨hL, hR⟩ := hsides i.castSucc i.succ Fin.castSucc_lt_succ
  apply area_inter_of_separating_face hQ (side (p i.castSucc) (p i.succ))
  · intro v hv
    simp [band] at hv
    rcases hv with rfl | rfl | rfl
    · simpa [anchors] using hL.le
    · simp [det_self_left]
    · simp [det_self_right]
  · intro v hv
    simp [band] at hv
    rcases hv with rfl | rfl | rfl
    · simpa [anchors] using hR.le
    · simp [det_self_left]
    · simp [det_self_right]
  · intro v hv hz
    simp [band] at hv
    rcases hv with rfl | rfl | rfl
    · exact False.elim (hL.ne' (by simpa [anchors] using hz))
    · simp [band]
    · simp [band]

private lemma mesh_inter
    (hlr : left < right) (hbottom : ∀ i, bottom < (p i).2)
    (hsides : ∀ i j, i < j → 0 < ctDet (p i) (p j) (left, bottom) ∧
      ctDet (p i) (p j) (right, bottom) < 0)
    (hQ : Function.Injective (Sum.elim p (anchors left right bottom))) :
    ∀ S ∈ faces n, ∀ U ∈ faces n,
      ctArea (Sum.elim p (anchors left right bottom)) S ∩
        ctArea (Sum.elim p (anchors left right bottom)) U =
        ctArea (Sum.elim p (anchors left right bottom)) (S ∩ U) := by
  have hswap {S U : Set (Vertex n)} :
      ctArea (Sum.elim p (anchors left right bottom)) U ∩
        ctArea (Sum.elim p (anchors left right bottom)) S =
        ctArea (Sum.elim p (anchors left right bottom)) (U ∩ S) →
      ctArea (Sum.elim p (anchors left right bottom)) S ∩
        ctArea (Sum.elim p (anchors left right bottom)) U =
        ctArea (Sum.elim p (anchors left right bottom)) (S ∩ U) :=
    fun h ↦ (Set.inter_comm _ _).trans (h.trans (congrArg _ (Set.inter_comm _ _)))
  have hcore (j : Fin (n+1)) (hj : Sum.inl j ∈ core (0 : Fin (n+1))) (i : Fin n) :
      j ≤ i.castSucc := by
    simp [core] at hj
    subst j
    exact Fin.zero_le _
  have hband (r : Fin 2) {i k : Fin n} (h : i < k)
      (j : Fin (n+1)) (hj : Sum.inl j ∈ band r i) : j ≤ k.castSucc := by
    simp [band] at hj
    change i.val < k.val at h
    rcases hj with rfl | rfl
    · change i.val ≤ k.val
      omega
    · change i.val + 1 ≤ k.val
      omega
  intro S hS U hU
  change S ∈ insert (core 0) _ at hS
  change U ∈ insert (core 0) _ at hU
  rcases Set.mem_insert_iff.mp hS with rfl | ⟨⟨r,i⟩,rfl⟩
  · rcases Set.mem_insert_iff.mp hU with rfl | ⟨⟨s,k⟩,rfl⟩
    · simp
    · exact earlier_face_inter hlr hbottom hsides hQ s k (fun j hj ↦ hcore j hj k)
  · rcases Set.mem_insert_iff.mp hU with rfl | ⟨⟨s,k⟩,rfl⟩
    · exact hswap (earlier_face_inter hlr hbottom hsides hQ r i (fun j hj ↦ hcore j hj i))
    · rcases lt_trichotomy i k with hik | rfl | hki
      · exact earlier_face_inter hlr hbottom hsides hQ s k (hband r hik)
      · fin_cases r <;> fin_cases s
        · simp
        · exact same_band_inter hsides hQ i
        · exact hswap (same_band_inter hsides hQ i)
        · simp
      · exact hswap (earlier_face_inter hlr hbottom hsides hQ r i (hband s hki))

private theorem covering
    (hweights : ∀ i j, i < j →
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
        a • ((left, bottom) : CTPoint) + b • ((right, bottom) : CTPoint) + c • p j = p i) :
    ∀ j : Fin (n+1), ∀ x ∈ ctArea (Sum.elim p (anchors left right bottom)) (core j),
      ∃ U ∈ faces n, x ∈ ctArea (Sum.elim p (anchors left right bottom)) U := by
  intro j
  induction j using Fin.induction with
  | zero =>
    intro x hx
    exact ⟨core 0, Set.mem_insert _ _, hx⟩
  | succ i ih =>
    intro x hx
    obtain ⟨a,b,c,ha,hb,hc,hs,hpt⟩ := hweights i.castSucc i.succ Fin.castSucc_lt_succ
    have hsplit := triangle_cover ha hb hc hs hpt
    simp [ctArea, core, anchors] at hx
    rw [hsplit] at hx
    rcases hx with (hx | hx) | hx
    · refine ⟨band 1 i, Set.mem_insert_of_mem _ ⟨(1,i), rfl⟩, ?_⟩
      simpa [ctArea, band, anchors, Set.insert_comm (p i.castSucc) (right, bottom)] using hx
    · exact ⟨band 0 i, Set.mem_insert_of_mem _ ⟨(0,i), rfl⟩, by
        simpa [ctArea, band, anchors] using hx⟩
    · exact ih x (by simpa [ctArea, core, anchors] using hx)

private theorem sorted_mesh (hp : StrictMono (fun i ↦ (p i).2)) :
    ∃ a : Fin 2 → CTPoint, ctMesh (Sum.elim p a)
      (convexHull ℝ (Set.range (Sum.elim p a))) (faces n) := by
  classical
  let heights : Finset ℝ := Finset.univ.image (fun i ↦ (p i).2)
  have hheight : heights.Nonempty :=
    ⟨(p 0).2, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let bottom := heights.min' hheight - 1
  have hb (i : Fin (n+1)) : bottom < (p i).2 := by
    have hm := Finset.min'_le heights (p i).2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    dsimp [bottom]
    linarith
  obtain ⟨left,right,hlr,hsides',hweights'⟩ := ExteriorFanGeometry.nested_triangle_weights p bottom hb
  have hsides i j (h : i < j) := hsides' i j (hp h)
  have hweights i j (h : i < j) := hweights' i j (hp h)
  let a := anchors left right bottom
  let Q := Sum.elim p a
  have hQ : Function.Injective Q := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j =>
        congr 1
        exact hp.injective (congrArg Prod.snd huv)
      | inr r =>
        have hz := congrArg Prod.snd huv
        fin_cases r <;> simp [Q, a, anchors] at hz <;> linarith [hb i]
    | inr r =>
      cases v with
      | inl i =>
        have hz := congrArg Prod.snd huv
        fin_cases r <;> simp [Q, a, anchors] at hz <;> linarith [hb i]
      | inr s =>
        have hz := congrArg Prod.fst huv
        fin_cases r <;> fin_cases s <;> simp [Q, a, anchors] at hz ⊢ <;> linarith
  have hsubset : Set.range Q ⊆ ctArea Q (core (Fin.last n)) := by
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl j =>
      show p j ∈ ctArea Q (core (Fin.last n))
      rcases (Fin.le_last j).lt_or_eq with hj | rfl
      · obtain ⟨u,v,w,hu,hv,hw,hs,hx⟩ := hweights j (Fin.last n) hj
        simpa [ctArea, core, Q, a, anchors] using
          mem_triangle.mpr ⟨u,v,w,hu.le,hv.le,hw.le,hs,hx⟩
      · exact subset_convexHull ℝ _ ⟨Sum.inl (Fin.last n), by simp [core], rfl⟩
    | inr r =>
      apply subset_convexHull ℝ _
      refine ⟨Sum.inr r, ?_, rfl⟩
      fin_cases r <;> simp [core]
  have hHull : convexHull ℝ (Set.range Q) = ctArea Q (core (Fin.last n)) :=
    Set.Subset.antisymm
      (convexHull_min hsubset (convex_convexHull _ _))
      (convexHull_mono (Set.image_subset_range _ _))
  refine ⟨a, hQ, ?_, ?_, ?_, mesh_inter hlr hb hsides hQ⟩
  · intro S hS
    change S ∈ insert (core 0) _ at hS
    rcases Set.mem_insert_iff.mp hS with rfl | ⟨⟨r,i⟩,rfl⟩
    · refine ⟨Sum.inr 0, Sum.inr 1, Sum.inl 0, rfl, ?_⟩
      have hd : 0 < (right - left) * ((p 0).2 - bottom) :=
        mul_pos (sub_pos.mpr hlr) (sub_pos.mpr (hb 0))
      simpa [Q, a, anchors, ctDet] using hd.ne'
    · refine ⟨Sum.inr r, Sum.inl i.castSucc, Sum.inl i.succ, rfl, ?_⟩
      obtain ⟨hL,hR⟩ := hsides i.castSucc i.succ Fin.castSucc_lt_succ
      fin_cases r
      · simpa [Q, a, anchors, det_rotate (left, bottom) (p i.castSucc) (p i.succ)] using hL.ne'
      · simpa [Q, a, anchors, det_rotate (right, bottom) (p i.castSucc) (p i.succ)] using hR.ne
  · intro v
    cases v with
    | inl j =>
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · exact ⟨core 0, Set.mem_insert _ _, by simp [core]⟩
      · exact ⟨band 0 i, Set.mem_insert_of_mem _ ⟨(0,i), rfl⟩, by simp [band]⟩
    | inr r =>
      refine ⟨core 0, Set.mem_insert _ _, ?_⟩
      fin_cases r <;> simp [core]
  · intro x
    constructor
    · rw [hHull]
      exact covering hweights (Fin.last n) x
    · rintro ⟨S, _, hx⟩
      exact convexHull_mono (Set.image_subset_range _ _) hx

end Sides

theorem sorted_compatible {n : ℕ} (p q : Fin (n+1) → CTPoint)
    (hp : StrictMono (fun i ↦ (p i).2)) (hq : StrictMono (fun i ↦ (q i).2)) :
    ∃ a b : Fin 2 → CTPoint, ctCompatible (Sum.elim p a) (Sum.elim q b) := by
  obtain ⟨a, ha⟩ := sorted_mesh hp
  obtain ⟨b, hb⟩ := sorted_mesh hq
  exact ⟨a, b, faces n, ha, hb⟩

end NestedMesh
