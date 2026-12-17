import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals
import Proofs.poly_coefficient_norms

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.Cone
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem jacobian_nonvanishing_selection {ι κ L : Type} [Fintype ι] [Fintype κ] [Field L] (J : ι → κ → L)
    (h : ∀ v : κ → L, (∀ i, ∑ l, v l * J i l = 0) → v = 0) :
    ∃ e : κ → ι, ∀ v : κ → L, (∀ k, ∑ l, v l * J (e k) l = 0) → v = 0 := by
  classical
  obtain ⟨κ', a, ha, h_deformation, hli⟩ := exists_linearIndependent' L J
  have : Finite κ' := Finite.of_injective a ha
  let : Fintype κ' := Fintype.ofFinite κ'
  have key : ∀ v : κ → L, (∀ k', ∑ l, v l * J (a k') l = 0) → v = 0 := by
    intro v frame_derivative_formula
    refine h v fun i => ?_
    let φ : (κ → L) →ₗ[L] L := ∑ l, v l • LinearMap.proj l
    have hφ : ∀ w, φ w = ∑ l, v l * w l := fun w => by simp [φ]
    have hle : Submodule.span L (Set.range J) ≤ LinearMap.ker φ := by
      rw [← h_deformation, Submodule.span_le]
      rintro _ ⟨k', rfl⟩
      simp [hφ, frame_derivative_formula k']
    have hi := hle (Submodule.subset_span ⟨i, rfl⟩)
    simpa [hφ] using hi
  have h1 : Fintype.card κ ≤ Fintype.card κ' := by
    let M : (κ → L) →ₗ[L] (κ' → L) := LinearMap.pi fun k' => ∑ l, J (a k') l • LinearMap.proj l
    have hM : Function.Injective M := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v frame_derivative_formula
      refine key v fun k' => ?_
      have hk := congrFun frame_derivative_formula k'
      simpa [M, mul_comm] using hk
    simpa using LinearMap.finrank_le_finrank_of_injective hM
  have h2 : Fintype.card κ' ≤ Fintype.card κ := by
    simpa using hli.fintype_card_le_finrank
  refine ⟨a ∘ Fintype.equivOfCardEq (le_antisymm h1 h2), fun v frame_derivative_formula => key v fun k' => ?_⟩
  simpa using frame_derivative_formula ((Fintype.equivOfCardEq (le_antisymm h1 h2)).symm k')

private theorem pderiv_rename_injective_cone_fundamental_theory {σ τ L : Type} [Fintype σ] [Fintype τ] [Field L] {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) (v y : τ → L) :
    ∑ l, v l * aeval y (pderiv l (rename f P)) = ∑ o, v (f o) * aeval (y ∘ f) (pderiv o P) := by
  classical
  symm
  refine Fintype.sum_of_injective f hf _ _ ?_ ?_
  · intro l hl
    rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hmem
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hmem)
    exact hl ⟨o, rfl⟩
  · intro o
    rw [pderiv_rename hf, aeval_rename]

private theorem weight_extension_injective {σ σ' K : Type} [CommRing K] {g : ℕ} {w : σ → K} (w' : σ' → K)
    {φ : σ → σ'} (hφ : Function.Injective φ) (hw : w' ∘ φ = w) (h : bounded_algebraic_dependence g w) : bounded_algebraic_dependence g w' := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename φ H, fun h0 => hH (rename_injective φ hφ (by simpa using h0)),
    (bounded_poly_closure_properties_holds σ σ' g g H H).2.2.2.2.2.2.2.2.2.1 hb φ, ?_⟩
  rw [aeval_rename, hw, hz]

private theorem evaluation_divisibility_monotone {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (hg : g ≤ g')
    (h : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (bounded_poly_closure_properties_holds (Option τ) (Option τ) g g' H H).1 hg hb, hz⟩

private theorem cone_construction_cone_fundamental_theory {n N A : ℕ} {L : Type} [Field L] (t : Fin n → L) (x : Fin N → L)
    (b : Fin N ⊕ Fin A → L) (P : Fin N → MvPolynomial (Option (Fin n)) ℤ)
    (R : Fin N ⊕ Fin A → MvPolynomial (Fin N ⊕ (Fin N ⊕ Fin A)) ℤ)
    (hP0 : ∀ p, aeval (fun o : Option (Fin n) => o.elim (x p) t) (P p) = 0)
    (hP1 : ∀ p, aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none (P p)) ≠ 0)
    (r_nonneg : ∀ k, aeval (Sum.elim x b) (R k) = 0)
    (hR : ∀ v : Fin N ⊕ Fin A → L, (∀ k, ∑ l, v l * aeval (Sum.elim x b) (pderiv (Sum.inr l) (R k)) = 0) → v = 0) :
    jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map Function.Embedding.inl)
      (Sum.elim (fun _ => 0) (Sum.elim (fun p => rename (fun o : Option (Fin n) => o.elim (Sum.inr (Sum.inl p)) Sum.inl)
        (P p)) fun k => rename Sum.inr (R k)))
      (Sum.elim t (Sum.elim x b)) := by
  classical
  set f : Fin N → Option (Fin n) → Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)) :=
    fun p o => o.elim (Sum.inr (Sum.inl p)) Sum.inl
  set y : Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)) → L := Sum.elim t (Sum.elim x b)
  have hf : ∀ p, Function.Injective (f p) := by
    intro p o o' h
    rcases o with _ | j <;> rcases o' with _ | j'
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simpa [f] using h
  have hT : ∀ i : Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Fin A)), i ∈ Finset.univ.map Function.Embedding.inl ↔ i.isLeft := by
    intro i
    cases i <;> simp
  have hyf : ∀ p, y ∘ f p = fun o => o.elim (x p) t := by
    intro p
    funext o
    cases o <;> rfl
  refine ⟨?_, ?_⟩
  · rintro (j | p | k) hi
    · exact absurd ((hT _).2 rfl) hi
    · simp only [Sum.elim_inr, Sum.elim_inl]
      rw [aeval_rename, hyf]
      exact hP0 p
    · simp only [Sum.elim_inr]
      rw [aeval_rename]
      exact r_nonneg k
  · intro v cons_le_sum_pairs frame_derivative_formula
    have hvx : ∀ p, v (Sum.inr (Sum.inl p)) = 0 := by
      intro p
      have hp := frame_derivative_formula (Sum.inr (Sum.inl p)) (by simp [hT])
      simp only [Sum.elim_inr, Sum.elim_inl] at hp
      rw [pderiv_rename_injective_cone_fundamental_theory (hf p), hyf, Fintype.sum_option] at hp
      rw [Finset.sum_eq_zero (fun j _ => by rw [show f p (some j) = Sum.inl j from rfl,
        cons_le_sum_pairs _ ((hT _).2 rfl), zero_mul]), add_zero] at hp
      exact (mul_eq_zero.1 hp).resolve_right (hP1 p)
    have hvb : (fun k => v (Sum.inr (Sum.inr k))) = 0 := by
      refine hR _ fun k => ?_
      have hk := frame_derivative_formula (Sum.inr (Sum.inr k)) (by simp [hT])
      simp only [Sum.elim_inr] at hk
      rw [pderiv_rename_injective_cone_fundamental_theory Sum.inr_injective, Fintype.sum_sum_type] at hk
      simpa [hvx, y] using hk
    funext i
    rcases i with j | p | k
    · exact cons_le_sum_pairs _ ((hT _).2 rfl)
    · exact hvx p
    · exact congrFun hvb k

theorem cone_jacobian_condition_holds : cone_property_5 := by
  intro G G' hG h_closed_bound s n Q L _ _ t x hs hQ hn hx hP S b h_exists_bound l
  classical
  obtain ⟨e, he⟩ := jacobian_nonvanishing_selection
    (fun i (k : Fin Q.N ⊕ Fin Q.A) => aeval (Sum.elim x b) (pderiv (Sum.inr k) (Q.constrained_kernel_image_submodule S i)))
    (hQ.pullback_uniqueness L x S b hx h_exists_bound)
  choose P hPb hP0 hP1 using hP
  have jacobian_nondegenerate := cone_construction_cone_fundamental_theory t x b P (fun k => Q.constrained_kernel_image_submodule S (e k)) hP0 hP1 (fun k => h_exists_bound (e k)) he
  have hT : ∀ i : Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A)),
      i ∈ Finset.univ.map Function.Embedding.inl ↔ i.isLeft := by
    intro i
    cases i <;> simp
  have hcard : Fintype.card (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) ≤ 2 * s := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hs.1
    omega
  have hbl := h_closed_bound.2.2.2.2.2.2.2.2.2.1 (2 * s) _ L _ _ _ hcard (fun i hi => by
    rcases i with j | p | k
    · exact absurd ((hT _).2 rfl) hi
    · exact (bounded_poly_closure_properties_holds (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) Unit s (2 * s) (rename _ (P p)) 0).1 (by omega)
        ((bounded_poly_closure_properties_holds _ _ s s (P p) (P p)).2.2.2.2.2.2.2.2.2.1 (hPb p) _)
    · exact (bounded_poly_closure_properties_holds (Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A))) Unit s (2 * s) (rename Sum.inr (Q.constrained_kernel_image_submodule S (e k))) 0).1
        (by omega) ((bounded_poly_closure_properties_holds _ _ s s (Q.constrained_kernel_image_submodule S (e k)) (Q.constrained_kernel_image_submodule S (e k))).2.2.2.2.2.2.2.2.2.1 ((hs.2 (e k)).2 S).1 Sum.inr))
    jacobian_nondegenerate (Sum.inr (Sum.inr l))
  let π : (Finset.univ.map (Function.Embedding.inl : Fin n ↪ Fin n ⊕ (Fin Q.N ⊕ (Fin Q.N ⊕ Fin Q.A)))) → Fin n :=
    fun u => Sum.getLeft u.1 ((hT _).1 u.2)
  have hπ : Function.Injective π := by
    rintro ⟨(j | _), hu⟩ ⟨(j' | _), hu'⟩ h
    · exact Subtype.ext (congrArg Sum.inl h)
    all_goals simp [hT] at hu hu'
  have hw : (fun o : Option (Fin n) => o.elim (b l) t) ∘ Option.map π =
      fun o => o.elim (Sum.elim t (Sum.elim x b) (Sum.inr (Sum.inr l))) fun u => Sum.elim t (Sum.elim x b) u.1 := by
    funext o
    rcases o with _ | ⟨(j | _), hu⟩
    · rfl
    · rfl
    · simp [hT] at hu
  have hsize : G (2 * s) ≤ G' s := by
    have hle : ∀ c, c ≤ G c := fun c =>
      (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) (c + 2)).trans (hG.1.2 c))
    have is_match_at : ∀ k c, c ≤ G^[k] c := by
      intro k c
      induction k with
      | zero => exact le_rfl
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hle _)
    have h2 : 2 * s ≤ G s := by
      have hsq : 2 * s ≤ (s + 2) ^ 2 := by nlinarith
      exact hsq.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.1.2 s))
    calc G (2 * s) ≤ G (G s) := hG.1.1 h2
      _ = G^[2] s := rfl
      _ ≤ G^[97] (G^[2] s) := is_match_at 97 _
      _ = G^[99] s := (Function.iterate_add_apply G 97 2 s).symm
      _ ≤ G' s := hG.2 s
  exact evaluation_divisibility_monotone hsize (weight_extension_injective _ (Option.map_injective hπ) hw hbl)

end bounded_height_framework.height_bound_conjectures_2.Cone
