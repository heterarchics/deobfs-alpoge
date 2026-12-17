import Proofs.linear_form_cross_product
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.finite_orbit_finiteness
open MvPolynomial IntermediateField E291425 Matrix height_chain_conjectures.approximation_germ_main height_chain_conjectures.W
open reduction_valuation_roth (ratio_in_field sqrt_eight_lambda_eta witt_ideal)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield reducible_to_good_system Lift torus_embedding_data derivative_integral_vanishing iterate_property_transfer)
noncomputable section
variable {κ k Ω W : Type} [Field κ] [Field k] [Field Ω] [Field W] [Algebra κ Ω] [Algebra κ W]

structure isogeny_data_structure_isogeny_data_and_algebraic_independence (G : homogeneous_injective_system κ 2) (m : ℕ) (ι : Fin 3 → hermitian_complex_structure Ω 1) (q : hermitian_complex_structure Ω 2) (m' : ℕ) (ι' : Fin 3 → hermitian_complex_structure Ω 1) (q' : hermitian_complex_structure Ω 2)
    (Φ : homogeneous_injective_system Ω 1) : Prop where
  pr : homogeneous_prime_annihilator m ι q
  h_annihilator_2 : homogeneous_prime_annihilator m' ι' q'
  app : ∃ c : Ω, c ≠ 0 ∧ ∀ t : Fin 2 → Ω, scaled_y0 ι' (Φ.primrec_fst_of_tuple t) = c • G.primrec_fst_of_tuple (scaled_y0 ι t)

section
variable {G : homogeneous_injective_system κ 2} {m m' m₂ m₂' : ℕ} {ι ι' ι₂ ι₂' : Fin 3 → hermitian_complex_structure Ω 1} {q q' q₂ q₂' r : hermitian_complex_structure Ω 2} {Φ Φ₂ : homogeneous_injective_system Ω 1}

theorem isogeny_data_structure_isogeny_data_and_algebraic_independence.on (h : isogeny_data_structure_isogeny_data_and_algebraic_independence G m ι q m' ι' q' Φ) (t : Fin 2 → Ω) : eval (G.primrec_fst_of_tuple (scaled_y0 ι t)) q' = 0 := by
  obtain ⟨c, c0, e⟩ := h.app
  have := finite_orbit_finiteness.on h.h_annihilator_2 dvd_rfl (Φ.primrec_fst_of_tuple t)
  rw [e] at this
  exact (mul_eq_zero.1 ((aeval_smul_homogeneous_valuation_ring_hom_properties_8 h.h_annihilator_2.hom.2 c _).symm.trans this)).resolve_left (pow_ne_zero _ c0)

variable [IsAlgClosed Ω]

theorem isogeny_data_structure_isogeny_data_and_algebraic_independence.degree_2 (h : isogeny_data_structure_isogeny_data_and_algebraic_independence G m ι q m' ι' q' Φ) : Φ.d * m' = m * G.d := by
  obtain ⟨c, -, e⟩ := h.app
  obtain ⟨i, hi⟩ := h.h_annihilator_2.ex
  refine (Φ.pull_preserves_homogeneity (h.h_annihilator_2.hom.1 i)).inj_right ?_ ((map_ne_zero_iff _ Φ.pull_map_injective).2 hi)
  rw [show Φ.pull (ι' i) = C c * bind₁ ι (map (algebraMap κ Ω) (G.F i)) from MvPolynomial.funext fun t => by
    rw [pull_eval_commute, map_mul, eval_C]
    exact (congrFun (e t) i).trans (congrArg (c * ·) ((eval_substitution_bind t _).trans (aeval_map_algebraMap Ω _ _)).symm)]
  exact (((G.hom i).map _).aeval ι h.pr.hom.1).C_mul c

theorem isogeny_data_structure_isogeny_data_and_algebraic_independence.mapped_sub (h : isogeny_data_structure_isogeny_data_and_algebraic_independence G m ι q m' ι' q' Φ) {n : ℕ} (hr : r.IsHomogeneous n)
    (z : ∀ t, eval (G.primrec_fst_of_tuple (scaled_y0 ι t)) r = 0) : q' ∣ r := by
  obtain ⟨c, -, e⟩ := h.app
  refine (h.h_annihilator_2.dvd_eventually hr).1 ((map_eq_zero_iff _ Φ.pull_map_injective).1 (MvPolynomial.funext fun t => ?_))
  rw [pull_eval_commute, map_zero]
  exact (eval_substitution_bind _ r).trans (by rw [e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 hr]; exact mul_eq_zero_of_right _ (z t))

theorem swap_sum_components [CharZero Ω] (rational_point_extension : good_triple_properties) (h₁ : isogeny_data_structure_isogeny_data_and_algebraic_independence G m ι q m' ι' q' Φ) (h₂ : isogeny_data_structure_isogeny_data_and_algebraic_independence G m₂ ι₂ q₂ m₂' ι₂' q₂' Φ₂) (d : q ∣ q₂) :
    m = m₂ ∧ ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, scaled_y0 ι₂ t = scaled_y0 ι (M *ᵥ t)) ∧
      (∀ t : Fin 2 → Ω, eval t Φ₂.to_matrix = 0 → eval (M *ᵥ t) Φ.to_matrix = 0) ∧ ∃ (M' : Matrix (Fin 2) (Fin 2) Ω) (c : Ω),
        M'.det ≠ 0 ∧ (∀ t : Fin 2 → Ω, scaled_y0 ι' t = scaled_y0 ι₂' (M' *ᵥ t)) ∧ ∀ t : Fin 2 → Ω, M' *ᵥ Φ.primrec_fst_of_tuple (M *ᵥ t) = c • Φ₂.primrec_fst_of_tuple t := by
  obtain ⟨rfl, M, hM, e⟩ := equiv_centers rational_point_extension h₁.pr h₂.pr d
  obtain ⟨rfl, M', hM', e'⟩ := equiv_centers rational_point_extension h₂.h_annihilator_2 h₁.h_annihilator_2 (h₂.mapped_sub h₁.h_annihilator_2.hom.2 fun t => e t ▸ h₁.on _)
  obtain ⟨c₁, z₁, a₁⟩ := h₁.app
  obtain ⟨c₂, z₂, a₂⟩ := h₂.app
  obtain ⟨D, norm_quotient_bound, hD⟩ := inj h₂.h_annihilator_2
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = (linear_map_preserves_reduction M hM).compose_morphism_pullback_composition (Φ.compose_morphism_pullback_composition (linear_map_preserves_reduction M' hM')) := ⟨_, rfl⟩
  have ap : ∀ t : Fin 2 → Ω, Θ.primrec_fst_of_tuple t = M' *ᵥ Φ.primrec_fst_of_tuple (M *ᵥ t) := fun t => by
    rw [hΘ, homogeneous_injective_system.compose_eval_morphism_pullback_composition, homogeneous_injective_system.compose_eval_morphism_pullback_composition, linear_form_map_eval_omega, linear_form_map_eval_omega]
  have dg : Θ.d = Φ₂.d := hΘ ▸ ((one_mul _).trans (mul_one _)).trans
    (Nat.eq_of_mul_eq_mul_right h₁.h_annihilator_2.to_nat_primrec (h₁.degree_2.trans h₂.degree_2.symm))
  have z : Φ₂.pull D * (Θ.F 0 * Φ₂.F 1 - Θ.F 1 * Φ₂.F 0) = 0 := MvPolynomial.funext fun t => by
    rw [map_zero, map_mul, map_sub, map_mul, map_mul, pull_eval_commute]
    exact hD Ω (Φ₂.primrec_fst_of_tuple t) (Θ.primrec_fst_of_tuple t) (c₁ / c₂) (div_ne_zero z₁ z₂) (by
      rw [ap, ← e', a₁, a₂, e, smul_smul, div_mul_cancel₀ _ z₂])
  obtain ⟨c, hc⟩ := ae_proportional Φ₂ (G := Θ.F) (dg ▸ Θ.hom 0) (sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left
    ((map_ne_zero_iff _ Φ₂.pull_map_injective).2 norm_quotient_bound)))
  refine ⟨rfl, M, hM, e, fun t z => ?_, M', c, hM', e', fun t => (ap t).symm.trans (_root_.funext fun i => ?_)⟩
  · have j : Θ.to_matrix = C c ^ 2 * Φ₂.to_matrix := by
      rw [homogeneous_injective_system.to_matrix, homogeneous_injective_system.to_matrix, det_fin_two, det_fin_two]
      simp only [of_apply]
      rw [hc, hc, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul, pderiv_C_mul]
      ring
    have := congrArg (eval t) j
    rw [map_mul, z, mul_zero, hΘ, homogeneous_injective_system.compose_jacobian, homogeneous_injective_system.compose_jacobian, map_mul, pull_eval_commute, map_mul, pull_eval_commute, linear_form_map_eval_omega] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (eval_nonzero_of_invertible_matrix _ _))).resolve_left (eval_nonzero_of_invertible_matrix _ _)
  · have := congrArg (eval t) (hc i)
    rwa [map_mul, eval_C] at this
end

variable {f : homogeneous_injective_system κ 2} {b : ℕ} {m : ℕ → ℕ} {ι : ℕ → Fin 3 → hermitian_complex_structure Ω 1} {q : ℕ → hermitian_complex_structure Ω 2} {φ : ℕ → homogeneous_injective_system Ω 1}

theorem shift_invariant_of_isogeny_sequence (h : degree_sequence_compatibility f b m ι q φ) (j : ℕ) :
    degree_sequence_compatibility f b (fun s => m (j + s)) (fun s => ι (j + s)) (fun s => q (j + s)) fun s => φ (j + s) :=
  ⟨fun _ => h.pr _, fun _ => h.step _⟩

variable [IsAlgClosed Ω]

theorem power_isogeny_correspondence (h : degree_sequence_compatibility f b m ι q φ) (n : ℕ) : isogeny_data_structure_isogeny_data_and_algebraic_independence (f.pow n) (m 0) (ι 0) (q 0) (m n) (ι n) (q n) (comp φ n) := by
  refine ⟨(h.pr 0).2, (h.pr n).2, ?_⟩
  induction n with
  | zero => exact ⟨1, one_ne_zero, fun t => by
      rw [one_smul, f.pow_eval_iterate]; exact congrArg _ (_root_.funext fun i => aeval_X t i)⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨c', e'⟩ := h.step n
    have k : ∀ s : Fin 2 → Ω, scaled_y0 (ι (n + 1)) ((φ n).primrec_fst_of_tuple s) = c' • f.primrec_fst_of_tuple (scaled_y0 (ι n) s) := fun s => _root_.funext fun i => by
      have := congrArg (aeval s) (e' i)
      rwa [homogeneous_injective_system.pull_aeval_commute, map_mul, aeval_C, eval_substitution_bind, aeval_map_algebraMap] at this
    refine ⟨c' * c ^ f.d, mul_ne_zero (fun z => ?_) (pow_ne_zero _ c0), fun t => ?_⟩
    · exact (φ n).eval_nonzero (one_ne_zero (α := Fin 2 → Ω)) ((h.pr (n + 1)).2.nz _ fun i =>
        (congrFun (k 1) i).trans (by rw [z, zero_smul]; rfl))
    · rw [approximation_germ_main.comp, homogeneous_injective_system.compose_eval_morphism_pullback_composition, k, e, f.lin_map_smul, smul_smul, homogeneous_injective_system.pow_succ_2, homogeneous_injective_system.compose_eval_morphism_pullback_composition]

theorem algebraically_closed_isogeny_condition [IsAlgClosed κ] (h : degree_sequence_compatibility f b m ι q φ) : divisibility_condition_construction_data f b (q 0) :=
  ⟨(h.pr 0).2.prime, (eval_2 (h.pr 0).2).1, fun i => ⟨q i, (eval_2 (h.pr i).2).1, (eval_2 (h.pr i).2).2.trans_le (h.pr i).1,
    prime_pull_divisibility (h.pr 0).2 (MvPolynomial.funext fun t => (eval_substitution_bind t _).trans ((up_eval_identity _ _ _).trans (((power_isogeny_correspondence h i).on t).trans
      (map_zero _).symm)))⟩⟩

theorem matrix_action_eq_mul_vec [IsAlgClosed k] [Algebra Ω W] (ρ : k →+* Ω) {L : Matrix (Fin 2) (Fin 2) k} (h : L.det ≠ 0) (s : Fin 2 → W) :
    (mul_mem_pow_subgroup ρ (linear_map_preserves_reduction L h)).primrec_fst_of_tuple s = L.map ((algebraMap Ω W).comp ρ) *ᵥ s :=
  _root_.funext fun i => by simp [map_poly_coeff_isogeny_data_and_algebraic_independence, linear_map_preserves_reduction, homogeneous_injective_system.primrec_fst_of_tuple, mulVec, dotProduct]

variable [CharZero Ω] [IsAlgClosed W] (rational_point_extension : good_triple_properties)
include rational_point_extension

theorem preserves_predicate_under_alg_equiv (e : Ω →ₐ[κ] W) (h : degree_sequence_compatibility f b m ι q φ) : degree_sequence_compatibility f b m (fun j i => map (e : Ω →+* W) (ι j i))
    (fun j => map (e : Ω →+* W) (q j)) fun j => mul_mem_pow_subgroup (e : Ω →+* W) (φ j) :=
  ⟨fun j => ⟨(h.pr j).1, relation_preserved_under_ring_hom_isogeny_data_and_algebraic_independence rational_point_extension _ (h.pr j).2⟩, fun j => (h.step j).elim fun c hc => ⟨e c, fun i => by
    have := congrArg (map (e : Ω →+* W)) (hc i)
    rwa [homogeneous_injective_system.pull, map_bind₁, map_mul, map_C, map_bind₁, MvPolynomial.map_map, e.comp_algebraMap] at this⟩⟩

theorem F_b_relation [IsAlgClosed κ] [IsAlgClosed k] [CharZero k] [CharZero W] [Algebra Ω W] [IsScalarTower κ Ω W] (ρ : k →+* Ω)
    {φ : ℕ → homogeneous_injective_system k 1} (h : degree_sequence_compatibility f b m ι q fun j => mul_mem_pow_subgroup ρ (φ j)) {n : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) Ω} (h0 : M₀.det ≠ 0)
    (h3 : ∀ v ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M₀ *ᵥ v) (comp (fun j => mul_mem_pow_subgroup ρ (φ j)) n).to_matrix = 0)
    {w t : Fin 2 → W} (hw : AlgebraicIndependent Ω w) (ht : t = (linear_map_preserves_reduction M₀ h0).primrec_fst_of_tuple w) (j : ℕ) :
    ∃ U : Set W, U.Finite ∧ ∀ (Ψ : W →ₐ[κ] W) (a : W), a ≠ 0 → Ψ ∘ scaled_y0 (ι 0) t = a • (f.pow j).primrec_fst_of_tuple (scaled_y0 (ι 0) t) →
      map (algebraMap Ω W) (q 0) ∣ up W (f.pow j) (map_subst_x Ψ (map (algebraMap Ω W) (q 0))) →
      Ψ (w 0 / w 1) ∈ U ∧ ∃ Θ : homogeneous_injective_system k 1, Θ.d = (f.pow j).d ∧ ∃ c : W, c ≠ 0 ∧ Ψ ∘ w = c • (mul_mem_pow_subgroup ρ Θ).primrec_fst_of_tuple t := by
  obtain ⟨𝓝, fin, h_jacobian_homogeneous⟩ := norm ((algebraMap Ω W).comp ρ) (comp (fun s => φ (j + s)) n).jacobian_is_homogeneous (homogeneous_injective_system.nonzero_charzero _)
  obtain ⟨y, hy⟩ : ∃ y : Fin 2 → W, y = (mul_mem_pow_subgroup ρ (comp φ j)).primrec_fst_of_tuple t := ⟨_, rfl⟩
  refine ⟨_, fin.image fun L => (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 0 / (L.map ((algebraMap Ω W).comp ρ) *ᵥ y) 1,
    fun Ψ a a0 hx hq => ?_⟩
  have H : degree_sequence_compatibility f b m (fun j i => map (algebraMap Ω W) (ι j i)) (fun j => map (algebraMap Ω W) (q j))
    fun j => mul_mem_pow_subgroup (algebraMap Ω W) (mul_mem_pow_subgroup ρ (φ j)) := preserves_predicate_under_alg_equiv rational_point_extension (IsScalarTower.toAlgHom κ Ω W) h
  obtain ⟨e, he⟩ : ∃ e, e = (Ψ : W →+* W).comp (algebraMap Ω W) := ⟨_, rfl⟩
  have H' : degree_sequence_compatibility f b m (fun j i => map e (ι j i)) (fun j => map e (q j)) fun j => mul_mem_pow_subgroup e (mul_mem_pow_subgroup ρ (φ j)) :=
    he ▸ preserves_predicate_under_alg_equiv rational_point_extension (Ψ.comp (IsScalarTower.toAlgHom κ Ω W)) h
  have S := power_isogeny_correspondence H j
  have pi : ∀ j (s : Fin 2 → W), scaled_y0 (fun l => map (algebraMap Ω W) (ι j l)) s = scaled_y0 (ι j) s := fun j s =>
    _root_.funext fun l => aeval_map_algebraMap W s _
  obtain ⟨em, M, hM, e1, eval2_hom_from_subring, -⟩ := swap_sum_components rational_point_extension (power_isogeny_correspondence (shift_invariant_of_isogeny_sequence H j) n) (power_isogeny_correspondence H' n) (S.mapped_sub ((h.pr 0).2.hom.2.map e) fun s => by
    have := on S.pr hq s
    rwa [up_eval_identity, MvPolynomial.map_map, ← he] at this)
  beta_reduce at em e1 eval2_hom_from_subring
  rw [map_poly_comp, map_poly_leading_coeff, map_poly_comp (algebraMap Ω W), map_poly_comp ρ fun s => φ (j + s), map_poly_leading_coeff, map_poly_leading_coeff, MvPolynomial.map_map] at eval2_hom_from_subring
  have r := fun v ratio_le_sum_cross => eval2_hom_from_subring (M₀.map e *ᵥ (e ∘ v)) (Eq.trans (congrArg (eval · _) (_root_.funext (e.map_mulVec M₀ v)).symm)
    ((eval_comp_ring_hom e _ _).trans ((congrArg e (h3 v ratio_le_sum_cross)).trans (map_zero e))))
  obtain ⟨L, l1, integral_operator_analytic, ν, hν⟩ := h_jacobian_homogeneous (M * M₀.map e) (by
    rw [det_mul, ← e.mapMatrix_apply, ← e.map_det]; exact mul_ne_zero hM ((_root_.map_ne_zero e).2 h0)) (by
    have c : ∀ a b : Ω, e ∘ ![a, b] = ![e a, e b] := fun a b => _root_.funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rintro _ (rfl | rfl | rfl) <;> rw [← mulVec_mulVec]
    · simpa only [c, map_one, map_zero] using r _ (.inl rfl)
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inl rfl))
    · simpa only [c, map_one, map_zero] using r _ (.inr (.inr rfl)))
  obtain ⟨c, c0, hc⟩ := S.app
  have nat_index_eq := hc t
  beta_reduce at nat_index_eq
  rw [pi, pi, map_poly_comp, map_poly_comp, eval_map_algebra_map_isogeny_data_and_algebraic_independence, ← hy] at nat_index_eq
  have pair_two_eq_add : scaled_y0 (ι j) (M *ᵥ (Ψ ∘ t)) = Ψ ∘ scaled_y0 (ι 0) t := (pi j _).symm.trans ((e1 _).symm.trans (_root_.funext fun l =>
    (eval_map _ _ _).trans (he ▸ (map_aeval t (Ψ : W →+* W) _).symm)))
  obtain ⟨D, norm_quotient_bound, hD⟩ := inj (h.pr j).2
  have yi : AlgebraicIndependent Ω y := hy ▸ alg_indep_map _ (ht ▸ alg_indep_map _ hw)
  obtain ⟨μ, hμ⟩ := G_base_constant (u := y) (v := M *ᵥ (Ψ ∘ t)) (fun z => yi.ne_zero 0 (congrFun z 0)) ((mul_eq_zero.1 (hD W y _ (a / c)
    (div_ne_zero a0 c0) (by rw [pair_two_eq_add, hx, nat_index_eq, smul_smul, div_mul_cancel₀ _ c0]))).resolve_left
      fun z => norm_quotient_bound (yi.eq_zero_of_aeval_eq_zero _ z))
  have pair_three_eq_mul : Ψ ∘ t = M₀.map e *ᵥ (Ψ ∘ w) := _root_.funext fun l => by
    rw [ht, linear_form_map_eval_algebra, he]; exact (Ψ : W →+* W).map_mulVec _ _ _
  have pair_four_eq_neg : Ψ ∘ w = (ν * μ) • L.map ((algebraMap Ω W).comp ρ) *ᵥ y := by
    rw [mul_smul, ← mulVec_smul _ μ, ← hμ, pair_three_eq_mul, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← smul_mulVec, hν, one_mulVec]
  have n0 : ν * μ ≠ 0 := left_ne_zero_of_mul ((congrFun pair_four_eq_neg 0).symm.trans_ne ((_root_.map_ne_zero Ψ).2 (hw.ne_zero 0)))
  refine ⟨⟨L, l1, ?_⟩, (comp φ j).compose_morphism_pullback_composition (linear_map_preserves_reduction L integral_operator_analytic), ?_, _, n0, by rw [map_poly_mul, homogeneous_injective_system.compose_eval_morphism_pullback_composition, ← hy, matrix_action_eq_mul_vec, pair_four_eq_neg]⟩
  · rw [map_div₀]
    exact (mul_div_mul_left _ _ n0).symm.trans (congrArg₂ (· / ·) (congrFun pair_four_eq_neg 0) (congrFun pair_four_eq_neg 1)).symm
  · have := (power_isogeny_correspondence h j).degree_2
    rw [map_poly_comp, show m j = m 0 from em, mul_comm (m 0)] at this
    exact (mul_one _).trans (Nat.eq_of_mul_eq_mul_right (h.pr 0).2.to_nat_primrec this)

end
end height_chain_conjectures.finite_orbit_finiteness
