import Proofs.height_valuation_bounds_3
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.height_valuation_bounds.Y
open IntermediateField Set Module transcendence_main_conjectures.valuation_height_bounds_2_2.W transcendence_main_conjectures.height_valuation_bounds.V
open Fintype (card)
variable {k K ι τ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype τ] {z : ι → K} {b φ : K} {c c' s : ℕ}

theorem derivation_commutes_automorphism {x : τ → K} (h : ∀ i, ∃ φ ≠ (0 : K), H k z c φ ∧ H k z c (φ * x i)) : ∃ φ ≠ (0 : K), H k z (card τ * c) φ ∧ ∀ i, H k z (card τ * c) (φ * x i) := by
  classical
  choose g degree_bound_s g1 g2 using h
  have joint_filter : ∑ _i : τ, c ≤ card τ * c := by rw [Finset.sum_const, smul_eq_mul]; rfl
  refine ⟨∏ i, g i, Finset.prod_ne_zero_iff.2 fun i _ => degree_bound_s i, (H_product_rule _ fun i _ => g1 i).mono joint_filter, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact ((H_product_rule _ fun i _ => g1 i).mul (g2 i)).mono ((Finset.sum_erase_add _ (fun _ => c) (Finset.mem_univ i)).trans_le joint_filter)
theorem height_product_bound_height_invariance_and_dependence (n : card τ ≤ s) {w : τ → K} (h : H k z c φ) (hw : ∀ o, H k z c (φ * w o)) {e : ℕ} (x : τ → Fin (e + 1)) :
    H k z (s * c * e) ((∏ _o : τ, φ ^ e) * ∏ o, w o ^ (x o : ℕ)) := by
  rw [← Finset.prod_mul_distrib]
  refine (H_product_rule _ (d := fun _ => c * e) fun o _ => ?_).mono (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]; exact Nat.mul_le_mul_right _ n)
  have := (house_pow_le_pow_house h (e - x o)).mul (house_pow_le_pow_house (hw o) (x o))
  rwa [← mul_add, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (x o).2)] at this
theorem algebraic_dependence_bound_height_invariance_and_dependence [CharZero k] (degree_bound_from_height_valuation_height_degree_bound : transcendence_main_conjectures.degree_bound_from_height_transcendence_main_conjectures) (hz : IsTranscendenceBasis k z) [FiniteDimensional (adjoin k (range z)) K] (hs : finrank (adjoin k (range z)) K ≤ s)
    (top : adjoin (adjoin k (range z)) {b} = ⊤) (hb : H k z c' b) (n : card ι ≤ s) {ι' : Type} [Finite ι'] {x : ι' → K} (commutator_defect_with_ab : adjoin k (range x) = ⊤) {l : τ → K}
    (coordinate_cell : card τ ≤ s + 1) (dep : ¬ AlgebraicIndependent k l) (phi_is_nonzero : φ ≠ 0) (h : H k z c φ) (hl : ∀ o, H k z c (φ * l o)) (hx : ∀ o, H k z c (φ * x o)) :
    ∃ P ≠ (0 : MvPolynomial τ k), P.totalDegree ≤ (s + 1) * (s * ((s + 1) * c + (s + 1) * c + c' * s + 1) ^ s) ∧ MvPolynomial.aeval l P = 0 := by
  classical
  by_contra! q
  obtain ⟨B, hB⟩ : ∃ B, B = (s + 1) * c + (s + 1) * c + c' * s + 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = s * B ^ s := ⟨_, rfl⟩
  rw [← hB, ← he] at q
  obtain ⟨R, m, r, y, lR, yx, alg_independent_y, e1, e2⟩ := valuation_integral_closure_2.W.basis_repr_decomposition x commutator_defect_with_ab (hz.cardinalMk_eq_trdeg.symm.trans (Cardinal.mk_fintype ι)) (l ∘ (Fintype.equivFin τ).symm)
    (mt (algebraicIndependent_equiv _).1 dep)
  have lR : ∀ i, l i ∈ R := fun i => by simpa using lR (Fintype.equivFin τ i)
  have choice_I2_lower_bound : LinearIndependent k fun α : τ → Fin (e + 1) => (⟨∏ i, l i ^ (α i : ℕ), prod_mem fun i _ => pow_mem (lR i) _⟩ : R) := LinearIndependent.of_comp R.val.toLinearMap
    (valuation_integral_closure_2.W.box l e fun A d v => by_contra fun e_two_arg_function => q A e_two_arg_function (d.trans (Nat.mul_le_mul_right e coordinate_cell)) v)
  have p0 : ∀ (σ : Type) [Fintype σ], ∏ _o : σ, φ ^ e ≠ 0 := fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ phi_is_nonzero
  have li := (linearIndependent_smul choice_I2_lower_bound (valuation_integral_closure_2.W.box y e fun A _ v => alg_independent_y (v.trans (map_zero _).symm))).map'
    (LinearMap.mulLeft k ((∏ _o : τ, φ ^ e) * ∏ _o : Fin m, φ ^ e)) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (mul_ne_zero (p0 _) (p0 _))))
  have := linear_independent_card_bound_height_valuation_bounds degree_bound_from_height_valuation_height_degree_bound hz.1 hs top hb li (c := (s + 1) * c * e + (s + 1) * c * e) fun x => by
    have := (height_product_bound_height_invariance_and_dependence coordinate_cell h hl x.1).mul (height_product_bound_height_invariance_and_dependence (w := y) (s := s + 1) (by rw [Fintype.card_fin]; omega) h (fun o => by obtain ⟨i, e⟩ := yx o; exact e ▸ hx i) x.2)
    rwa [mul_mul_mul_comm] at this
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add] at this
  have := (Nat.pow_le_pow_right e.succ_pos (show card ι + 1 ≤ card τ + m by omega)).trans this
  have box_power : 1 ≤ B := by omega
  have := this.trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_left (show _ ≤ B * (e + 1) by
    rw [hB]; generalize (s + 1) * c = x; generalize c' * s = y; nlinarith [Nat.zero_le (y * e), Nat.zero_le x]) _))
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  have := (Nat.le_of_mul_le_mul_right this (pow_pos e.succ_pos _)).trans (Nat.mul_le_mul_left s (Nat.pow_le_pow_right box_power n))
  omega
theorem all_elements [CharZero k] {Ω μ ν : Type} [Field Ω] [Algebra k Ω] [Algebra Ω K] [IsScalarTower k Ω K] [Finite μ] [Finite ν] {t : τ → Ω} (ht : IsTranscendenceBasis k t)
    {e : μ → Ω} (cartan_element_bracket_action : adjoin k (range e) = ⊤) {g : ν → K} (tg : adjoin Ω (range g) = ⊤) : ∃ (d : ℕ) (u : Fin d → K) (θ : K), (∀ i, u i ∈ range g) ∧ IsTranscendenceBasis Ω u ∧
      θ ∈ Submodule.span k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ∧ adjoin k (range fun o : Option (τ ⊕ Fin d) => o.elim θ (Sum.elim (algebraMap Ω K ∘ t) u)) = ⊤ := by
  have a0 : Algebra.IsAlgebraic (Algebra.adjoin Ω (range g)) K := ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, tg.ge trivial⟩ : adjoin Ω (range g)))⟩
  obtain ⟨d, u, case_split_complex_function, hu⟩ : ∃ (m : ℕ) (y : Fin m → K), (∀ i, y i ∈ range g) ∧ IsTranscendenceBasis Ω y := by
    obtain ⟨Y, yx, hY⟩ := exists_isTranscendenceBasis_subset (R := Ω) (range g)
    have := ((finite_range g).subset yx).fintype
    exact ⟨_, _, fun i => yx (Subtype.property _), hY.comp_equiv (Fintype.equivFin Y).symm⟩
  have := (derivation_approximation_framework.transcendence_basis_glue ht hu).isAlgebraic_field
  have tt : adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) = ⊤ := top_unique fun x _ => by
    have : x ∈ adjoin Ω (range g) := tg.ge trivial
    induction this using adjoin_induction with
    | mem x m => obtain ⟨i, rfl⟩ := m; exact subset_adjoin _ _ ⟨.inr i, rfl⟩
    | algebraMap r => exact (adjoin_le_iff (T := (adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g))).comap (IsScalarTower.toAlgHom k Ω K))).2 (by
        rintro _ ⟨i, rfl⟩; exact subset_adjoin k (range (Sum.elim (algebraMap Ω K ∘ e) g)) ⟨.inl i, rfl⟩) (cartan_element_bracket_action.ge trivial)
    | add x y _ _ p q => exact add_mem (p trivial) (q trivial)
    | inv x _ p => exact inv_mem (p trivial)
    | mul x y _ _ p q => exact mul_mem (p trivial) (q trivial)
  obtain ⟨t1, _⟩ := adjoin_finite_generates_top (adjoin k (range (Sum.elim (algebraMap Ω K ∘ t) u))) (finite_range _) tt
  obtain ⟨θ, m, t2⟩ := prime_factor_vanishing _ t1
  refine ⟨d, u, θ, case_split_complex_function, hu, m, ?_⟩
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : adjoin k (insert θ (range (Sum.elim (algebraMap Ω K ∘ t) u))) = ⊤ := by rw [← union_singleton, ← adjoin_adjoin_left, t2, restrictScalars_top]
  rw [Option.range_eq]
  exact bound_on_bind_one_pow_lie_lattice_entry_bounds
theorem build_step_result {s c : ℕ} (hc : c = (s + s * s + (s + 1)) * (s * s + s + 1)) :
    s + (s + 1) * (s * ((s + 1) * c + (s + 1) * c + (s * s + s) * s + 1) ^ s) ≤ W.iterated_ack 7 (100 ^ 2) s := by
  have h : W.bounded_by_m 7 5 s ((s + 1) * c) := hc ▸ .mul (.step_succ .le_of_le_R) (.mul (.add (.add .le_of_le_R (.mul .le_of_le_R .le_of_le_R)) (.step_succ .le_of_le_R)) (.step_succ (.add (.mul .le_of_le_R .le_of_le_R) .le_of_le_R)))
  exact W.bounded_by_m.mono (j := 12) (.add .le_of_le_R (.mul (.step_succ .le_of_le_R) (.mul .le_of_le_R (.pow (.step_succ (.add (.add h h) (.mul (.add (.mul .le_of_le_R .le_of_le_R) .le_of_le_R) .le_of_le_R))) .le_of_le_R))))
end transcendence_main_conjectures.height_valuation_bounds.Y
