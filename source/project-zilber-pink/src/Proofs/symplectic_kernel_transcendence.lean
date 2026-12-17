import Proofs.analytic_set_sections
import Proofs.bounded_presentation_valuation
import Proofs.analytic_equiv_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.I
open Filter Topology Matrix MvPolynomial
open matrix_quadratic_form_bounds.good_uniformization_hypotheses matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {g M : ℕ}

def form_preservation_diophantine (g M : ℕ) : Subgroup (multiplicative_submultiplicative g) := lift_matrix_invariance g M ⊓ (((Int.castRingHom (ZMod 4)).mapMatrix :
  matrix_over g ℤ →+* matrix_over g (ZMod 4)).toMonoidHom.comp (symplecticGroup (Fin g) ℤ).subtype).ker

theorem mem_gamma_iff_conj_and_unit {γ : multiplicative_submultiplicative g} : γ ∈ form_preservation_diophantine g M ↔ γ ∈ lift_matrix_invariance g M ∧ approx_mod_integer 4 γ.1 1 := and_congr_right' (by
  change (Int.castRingHom (ZMod 4)).mapMatrix γ.1 = 1 ↔ _
  rw [← map_one (Int.castRingHom (ZMod 4)).mapMatrix, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd _ 4)

theorem equal_invariant_implies_gamma_twist (choice_q_H_pi_bound : symplectic_action_axiom) (a2 : matrix_quadratic_form_bounds.differential_order) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) {𝒯} (lv : filtration_pair g M 𝒯) {c₀ : separating_model_data g M} {T v v'} (h : v ∈ saturation_set M c₀ T)
    (h' : v' ∈ saturation_set M c₀ T) (e : coordinate_function_symmetric_matrix_foundation M c₀ T v = coordinate_function_symmetric_matrix_foundation M c₀ T v') : ∃ γ ∈ form_preservation_diophantine g M, v' = extend_action γ v := by
  have st := (a2 g M 𝒯 lv).1
  obtain ⟨-, h4, _, _, _, -, -, -, -, -, b⟩ := lv
  obtain ⟨γ, hγ, e⟩ := b.sep _ h.1 _ h'.1 ⟨_, div_ne_zero h'.2.1 h.2.1, funext fun c => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← div_eq_iff h'.2.1]
    exact (congrFun e (some c)).symm⟩
  have d : ((4 : ℕ) : ℤ) ∣ (2 * M : ℕ) := Int.natCast_dvd_natCast.2 (h4.mul_left 2)
  have k : ∀ τ ∈ symm_implies g, multiplicative_action_instance (-γ.1) τ = multiplicative_action_instance γ.1 τ := fun τ hτ => by
    obtain ⟨a, b, c, d⟩ := choice_q_H_pi_bound g
    rw [a, a, show omega_is_good (-γ.1) = -1 * omega_is_good γ.1 by ext; simp [omega_is_good], ((d _ (b γ).1).2 τ hτ).2.2 _
      (SymplecticGroup.neg_mem (one_mem _)), (c _).2]
  replace e := (((delta_eq_difference g).2.1 v').1.symm.trans (congrArg restrict_upper e))
  obtain c | c := b.gamma_component_divisibility γ hγ
  · exact ⟨γ, mem_gamma_iff_conj_and_unit.2 ⟨hγ, fun i j => d.trans (c i j)⟩, e⟩
  · refine ⟨⟨-γ.1, SymplecticGroup.neg_mem γ.2⟩, mem_gamma_iff_conj_and_unit.2 ⟨(st _).2 fun τ hτ => (k τ hτ).symm ▸
      (st γ).1 hγ τ hτ, fun i j => ?_⟩, e.trans (congrArg restrict_upper (k _ h.1).symm)⟩
    have := (d.trans (c i j)).neg_right
    rwa [← Matrix.neg_apply, sub_neg_eq_add, neg_add'] at this

theorem canonical_element_in (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) {c₀ : separating_model_data g M} {T : Finset (separating_model_data g M)} (hT : T.card = 4 ^ g) {τ} (h : τ ∈ symm_implies g)
    (h0 : rational_theta_series M τ c₀ ≠ 0) {x} (e : growth_factor_growth_sequence_moments M c₀ τ = x) (hx : ∀ c ∈ T, x c ≠ 0) :
    restrict_upper τ ∈ saturation_set M c₀ T ∧ coordinate_function_symmetric_matrix_foundation M c₀ T (restrict_upper τ) = fun o => o.elim (∏ c ∈ T, x c)⁻¹ x := by
  have s := (delta_eq_difference g).1 τ h
  subst e
  refine ⟨⟨show sym (restrict_upper τ) ∈ symm_implies g from s.symm ▸ h, s.symm ▸ h0, s.symm ▸ Finset.prod_ne_zero_iff.2 fun c hc =>
    (div_ne_zero_iff.1 (hx c hc)).1⟩, funext fun o => ?_⟩
  simp only [coordinate_function_symmetric_matrix_foundation, s, growth_factor_growth_sequence_moments, Z_F_family, Finset.prod_div_distrib, Finset.prod_const, hT, inv_div]

theorem eventually_for_mvpoly {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ Y : ℕ in atTop, integer_matrix_properties f Y (2 ^ Y) := by
  obtain ⟨D, B, h⟩ : ∃ D B, integer_matrix_properties f D B := by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨_, _, integer_matrix_properties.C a⟩
    | add p q hp hq =>
      obtain ⟨D, B, h⟩ := hp
      obtain ⟨D', B', h'⟩ := hq
      exact ⟨_, _, (h.mono (le_max_left D D') le_rfl).add (h'.mono (le_max_right D D') le_rfl)⟩
    | mul_X p i hp => obtain ⟨D, B, h⟩ := hp; exact ⟨_, _, h.mul (integer_matrix_properties.X i)⟩
  filter_upwards [eventually_ge_atTop D, (tendsto_pow_atTop_atTop_of_one_lt
    (one_lt_two (α := ℝ))).eventually_ge_atTop B] with Y h1 h2 using h.mono h1 h2

theorem rank_preserved_under_injective_rename {σ τ : Type} {f : MvPolynomial σ ℤ} {D B} (h : integer_matrix_properties f D B) (k : σ → τ) :
    integer_matrix_properties (rename k f) D B := fun t ρ h1 h2 => aeval_rename k t f ▸ h _ ρ h1 fun i => h2 _

theorem size (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {σ : Type} [Fintype σ] {f : MvPolynomial σ ℤ} {D Y : ℕ} (h : integer_matrix_properties f D (2 ^ D))
    (hY : (Fintype.card σ + 1) * D ≤ Y) : size_bound_class Y f := by
  classical
  obtain ⟨a, b⟩ := p1 σ f D _ h
  refine ⟨Nat.cast_le.2 (a.trans (le_trans (by nlinarith) hY)),
    (Finset.sum_le_card_nsmul _ _ _ fun μ _ => b μ).trans (le_trans ?_ (Real.exp_le_exp.2 (Nat.cast_le.2 hY)))⟩
  have := Finset.card_le_card_of_injOn (s := f.support) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
    (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
      Finset.mem_range_succ_iff.2 ((monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree f i).trans a)))
    DFunLike.coe_injective.injOn
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at this
  rw [nsmul_eq_mul, Nat.cast_mul, Real.exp_nat_mul, pow_succ]
  refine mul_le_mul ((Nat.cast_le.2 this).trans ?_) ?_ (by positivity) (by positivity)
  · push_cast
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  · rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ zero_le_two (one_add_one_eq_two (R := ℝ) ▸ Real.add_one_le_exp 1) _

section
variable {L : Type} [Field L] [CharZero L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
  {ξ : Fin m → L} {ev : integral_closure_with_rationals T →+* ℂ}

def family_of_points (T : Fin (n + 1) → L) (ξ : Fin m → L) : Set ((Option (Fin n) → ℂ) × (Fin m → ℂ)) :=
  {x | ∃ φ : integral_closure_with_rationals T →+* ℂ, x.1 = matrix_to_complex (fun i => val φ (T i)) ∧ ∀ i, x.2 i = val φ (ξ i)}

theorem evaluation_set_is_closed (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) : IsClosed (family_of_points T ξ) := by
  choose G _ hG using h.poly
  have a1 := xi_i_in_T_span h
  let j : MvPolynomial (Fin m) ℚ →+* integral_closure_with_rationals T := (aeval ξ : _ →ₐ[ℚ] L).toRingHom.codRestrict (integral_closure_with_rationals T) fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using mem_adjoin_of_ratCast T a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using a1 i)
  have boolean_component_weight : ∀ (φ : integral_closure_with_rationals T →+* ℂ) i, φ (j (MvPolynomial.X i)) = val φ (ξ i) := fun φ i =>
    (val_finite_eq_eval φ _).symm.trans (congrArg _ (aeval_X ξ i))
  have hT : ∀ (φ : integral_closure_with_rationals T →+* ℂ) (s : Fin m → ℂ), (∀ i, s i = val φ (ξ i)) →
      (fun i => val φ (T i)) = fun i => aeval s (G i) := fun φ s h => funext fun i => by
    rw [← hG, val_phi_aeval φ a1, funext h]
  have matrix_entry_bound_conjTranspose : ∀ {R : Type} [CommRing R] [Algebra R ℂ] (f : MvPolynomial (Fin m) R),
      Continuous fun x : (Option (Fin n) → ℂ) × (Fin m → ℂ) => aeval x.2 f := fun f => by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact (continuous_eval _).comp continuous_snd
  convert (isClosed_eq continuous_fst (continuous_pi fun o => matrix_entry_bound_conjTranspose (G ((finSuccEquiv n).symm o)))).inter
    (isClosed_biInter fun f (_ : f ∈ {f | j f = 0}) => isClosed_eq (matrix_entry_bound_conjTranspose f) (continuous_const (y := 0)))
    using 1
  refine Set.ext fun x => ⟨fun ⟨φ, h1, h2⟩ => ⟨h1.trans (congrArg matrix_to_complex (hT φ _ h2)), Set.mem_iInter₂.2
    fun f hf => ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
  · exact (RingHom.congr_fun (ringHom_ext' (f := (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom) (g := φ.comp j)
      (Subsingleton.elim _ _) fun i => (aeval_X x.2 i).trans ((h2 i).trans (boolean_component_weight φ i).symm)) f).trans
      ((congrArg φ hf).trans (map_zero φ))
  · obtain ⟨φ, hφ⟩ := block_embed _ _ ℂ j (aeval x.2 : _ →ₐ[ℚ] ℂ).toRingHom (fun a => by
      obtain ⟨p, p1, p2⟩ := (den_one_iff_int_mul ((integral_closure_with_rationals T).subtype.comp j)).2 fun O hO => mem_iff_valuation_subring_transcendence_valuation_bounds_3.1 a.2 O
        (fun i => hG i ▸ aeval_in_subfield O (fun k => by simpa [j] using hO (MvPolynomial.X k)) _)
        fun q => by simpa [j] using hO (C q)
      exact ⟨p, p1, Subtype.ext ((Polynomial.hom_eval₂ p j (integral_closure_with_rationals T).subtype a).trans p2)⟩)
      fun f hf => by have := Set.mem_iInter₂.1 h2 f hf; exact this
    have := fun i => ((aeval_X (R := ℚ) x.2 i).symm.trans (RingHom.congr_fun hφ _).symm).trans (boolean_component_weight φ i)
    exact ⟨φ, h1.trans (congrArg matrix_to_complex (hT φ _ this).symm), this⟩

theorem ext_galois_basis [IsAlgClosed L] (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (op : embedding_continuity) (h : presentation_data_descent_data_frobenius_lifting S X Z T ξ ev N) {Q : bezout_coprime_data (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : integral_closure_with_rationals T →+* ℂ) k, eval_mod_p (Q.P k) (matrix_to_complex fun i => val φ (T i)) (val φ (ξ k)) = 0) {i K} (hK : 0 < K)
    (hi : ξ i ^ K = 1) : analytic_set_structure Q ({x | x.2 i = S i} ∩ family_of_points T ξ) := by
  classical
  have a1 := xi_i_in_T_span h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (evaluation_set_is_closed block_embed h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [matrix_to_complex])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds (((Polynomial.nthRootsFinset K (1 : ℂ)).erase
          (S i)).finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => (Finset.mem_erase.1 h).1 h0))))]
      with w ⟨ψ, p1, p2, two_pow_le_ack_three⟩
    exact ⟨_, p2, by_contra fun h => two_pow_le_ack_three (Finset.mem_erase.2 ⟨h, (Polynomial.mem_nthRootsFinset hK _).2 (by
      rw [← val_map_pow ψ (a1 i), hi, val_phi_one])⟩), ψ, funext fun o => by simp [matrix_to_complex, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_xi_bound h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, matrix_to_complex] using norm_le_pi_norm w (finSuccEquiv n l)

omit [CharZero L] in
theorem nz {I : index_data_structure g M m} {t} (h : Is I X ξ t) (a1 : ∀ i, ξ i ∈ integral_closure_with_rationals T) : ∃ R, covering_set_property R ∧ ∀ φ : integral_closure_with_rationals T →+* ℂ,
    val φ (ξ I.z) ≠ 0 → ∀ j, ∀ c ∈ R, val φ (ξ (cond j I.u' I.u c)) ≠ 0 := by
  obtain ⟨R, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · have : ∀ (φ : integral_closure_with_rationals T →+* ℂ) i (u : separating_model_data g M → Fin m), ξ i * ∏ c ∈ R, ξ (u c) = 1 →
        ∀ c ∈ R, val φ (ξ (u c)) ≠ 0 := fun φ i u e => by
      replace e := congrArg (val φ) e
      rw [val_map_mul φ (a1 _) (prod_mem fun _ _ => a1 _), val_phi_finset_prod φ _ fun _ _ => a1 _, val_phi_one] at e
      exact Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one e)
    exact ⟨R, h.1, fun φ _ j => j.rec (this φ _ _ h.2.1) (this φ _ _ h.2.2.1)⟩
  · obtain ⟨-, h1, -, -, h2, -, h3, ⟨R, h4, h5⟩, -⟩ := h
    refine ⟨R, h4, fun φ h0 j c hc => ?_⟩
    obtain ⟨e1, e2⟩ := (h3 c (Finset.disjoint_left.1 h5 hc)).imp (congrArg (val φ)) (congrArg (val φ))
    rw [val_map_mul φ (a1 _) (a1 _), val_phi_one] at e2
    rw [val_map_mul φ (pow_mem (a1 _) _) (a1 _), val_map_pow φ (a1 _), val_map_pow φ (a1 _)] at e1
    rw [show ξ (cond j I.u' I.u c) = ξ (I.u c) from j.rec rfl (h2 c)]
    exact ne_zero_pow h1.ne' (e1 ▸ mul_ne_zero (pow_ne_zero _ h0) (left_ne_zero_of_mul_eq_one e2))

theorem eval_mul_X0_identity (t : Fin (n + 1) → ℂ) (J : MvPolynomial (Fin (n + 1)) ℤ) :
    eval (matrix_to_complex t) (int_to_complex_polynomial (rename_polynomial_with_factor J)) = aeval t (MvPolynomial.X 0 * J) := by
  rw [int_to_complex_polynomial, eval_map, rename_polynomial_with_factor, eval₂_rename, show matrix_to_complex t ∘ finSuccEquiv n = t from funext fun i => by simp [matrix_to_complex]]
  rfl

end

def separable_element {d e : Type} (h : MvPolynomial d ℂ) (𝒞 : Set ((d → ℂ) × (e → ℂ))) (c₀ : separating_model_data g M) (R : Finset (separating_model_data g M))
    (u : separating_model_data g M → e) : Set (full_point g d e) :=
  {p | eval p.1 h ≠ 0 ∧ (p.1, p.2.2) ∈ 𝒞 ∧ p.2.1 ∈ saturation_set M c₀ R ∧
    coordinate_function_symmetric_matrix_foundation M c₀ R p.2.1 = fun o => o.elim (∏ c ∈ R, p.2.2 (u c))⁻¹ fun c => p.2.2 (u c)}

theorem lift_concat (choice_q_H_pi_bound : symplectic_action_axiom) (a2 : matrix_quadratic_form_bounds.differential_order) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (d1 : group_double_covering_embedding) (d2 : pairing_axiom)
    (pr : subgroup_lift_for_polynomials) {𝒯} (lv : filtration_pair g M 𝒯) {L : Type} [Field L] [CharZero L] {m n X Y a : ℕ} {I : index_data_structure g M m} {c₀ R}
    {T : Fin (n + 1) → L} {ξ : Fin m → L} {J} {Q : bezout_coprime_data (Option (Fin n)) (Fin m)} {𝒟}
    (q_bracket_bound : ¬MvPolynomial.X 0 ∣ J) (sz : size_bound_class Y (rename_polynomial_with_factor J)) (dg : J.totalDegree ≤ Y)
    (ev_negation_identity : Q.h = int_to_complex_polynomial (rename_polynomial_with_factor J) ^ (a + 1)) (four_arg_typed_product : ∀ k, (Q.P k).natDegree ≤ X) (hY : X ^ Fintype.card (Fin m) ≤ Y)
    (pointwise_has_witness : ∀ (σ : L ≃ₐ[kernel_sub T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integral_closure_with_rationals T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * eval_ring_hom_transcendence_valuation_bounds_3 T J) ^ k)
    (b : analytic_set_structure Q 𝒟) (hD : ∀ p ∈ 𝒟, p.2 I.ζ = ex (1 / (8 * M ^ 2)) ∧ p ∈ family_of_points T ξ)
    (matrix_map_subtype : ∀ j, good_set_conditions (int_to_complex_polynomial (rename_polynomial_with_factor J)) (separable_element (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒟 c₀ R (cond j I.u' I.u)) (form_preservation_diophantine g M)) {w₀ s₀}
    {v₀ : Bool → upper_triangle_function g} (h0 : ∀ j, (w₀, v₀ j, s₀) ∈ separable_element (int_to_complex_polynomial (rename_polynomial_with_factor J)) 𝒟 c₀ R (cond j I.u' I.u)) :
    ∃ 𝒮 Γ ρ, auxiliary_structure_for_height_bound I c₀ T ξ Y J 𝒮 Γ ρ ∧ (w₀, symmetric_block_matrix v₀, s₀) ∈ 𝒮 := by
  classical
  have h1 : ∀ {w}, eval w (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → eval w Q.h ≠ 0 := fun h0 => by
    rw [ev_negation_identity, map_pow]; exact pow_ne_zero _ h0
  obtain ⟨Γ', ρ, r1, r2, minimum_exponential_sum_implies_zero_derivative, fin24_to_fin4_integer_table⟩ := pr g _ _ _ _ _ (fun j => ⟨matrix_map_subtype j, fun p hp => hp.2.2.1.1⟩) fun x hx =>
    (b.inj c0 x (h1 hx)).imp fun W h => ⟨h.1, h.2.mono (by
      rintro y ⟨h, _, _, h'⟩; exact ⟨h, h'.2.1⟩)⟩
  obtain ⟨𝒮, hS, h_good_set_exists⟩ := (exists_eq_right (p := fun S => good_set_conditions (int_to_complex_polynomial (rename_polynomial_with_factor J)) S Γ')).2 r1
  have p2 : (w₀, symmetric_block_matrix v₀, s₀) ∈ 𝒮 := h_good_set_exists.superset ⟨_, rfl, h0⟩
  obtain ⟨Γ, g1, g2, eta2_over_eta3_cubed⟩ := int_valuation c2 group_action_cocycle hS p2
  have sub := fun p (hp : p ∈ _) => h_good_set_exists.subset (connectedComponentIn_subset 𝒮 (w₀, symmetric_block_matrix v₀, s₀) hp)
  obtain ⟨-, -, -, fourier_transform_sum_b_identity⟩ := d2 g
  refine ⟨_, Γ, fun j => (ρ j).comp (Subgroup.inclusion g1), ⟨q_bracket_bound, sz, dg, g2, fun p hp => ?_,
    fun γ p hp => ?_, isConnected_connectedComponentIn_iff.2 p2, ⟨fun p hp => (sub p hp).imp fun _ h => h.1,
      fun γ => r2 (Subgroup.inclusion g1 γ)⟩, fun γ hγ x y => ?_, fun j γ => mem_gamma_iff_conj_and_unit.1 (minimum_exponential_sum_implies_zero_derivative j _), fun w => ?_,
    fun p hp => ?_, pointwise_has_witness⟩, mem_connectedComponentIn p2⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    exact e ▸ ((fourier_transform_sum_b_identity v).2 fun j => (h j).2.2.1.1).1
  · obtain ⟨v, e, h⟩ := sub p hp
    have := fun j => ((group_action_cocycle g (v j)).2 _ (((matrix_map_subtype j).mem _ (h j)).2 _ (minimum_exponential_sum_implies_zero_derivative j (Subgroup.inclusion g1 γ)))).2.1
    simp only [sum_deriv_f_eval, auxiliary_main, fiber_action_on_point, e, ((fourier_transform_sum_b_identity v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 (Subgroup.inclusion g1 γ)),
      (fourier_transform_sum_b_identity _).1]
    exact ⟨this false, this true⟩
  · obtain ⟨f1, f2, -⟩ := d1 g
    obtain ⟨φ, l_fixes_vector_c, -, -, bracket_mul_vec_commute_phi⟩ := f1 ℤ
    obtain ⟨i, p, rfl⟩ := f2 x
    obtain ⟨j, q, rfl⟩ := f2 y
    rw [r2 ⟨γ, g1 hγ⟩, ← l_fixes_vector_c, ← map_one φ, ← map_sub, l_fixes_vector_c, bracket_mul_vec_commute_phi]
    split_ifs
    exacts [(mem_gamma_iff_conj_and_unit.1 (minimum_exponential_sum_implies_zero_derivative j _)).2 p q, dvd_zero _]
  · obtain ⟨F, f1, f2⟩ := few_optimal_unfold Q four_arg_typed_product w
    generalize connectedComponentIn 𝒮 _ = 𝒞 at sub eta2_over_eta3_cubed
    have term_soudpy := fun s => Classical.epsilon_spec (p := fun v => (w, v, s) ∈ 𝒞)
    refine ⟨(F.filter fun s => ∃ v, (w, v, s) ∈ 𝒞).image fun s => (Classical.epsilon fun v => (w, v, s) ∈ 𝒞, s),
      Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (f1.trans hY))),
      Finset.forall_mem_image.2 fun s hs => term_soudpy s (Finset.mem_filter.1 hs).2,
      fun q hq => ?_⟩
    have hq' := term_soudpy q.2 ⟨q.1, hq⟩
    obtain ⟨v, e, h⟩ := sub _ hq
    obtain ⟨v', e', h'⟩ := sub _ hq'
    choose δ s1 s2 using fun j => equal_invariant_implies_gamma_twist choice_q_H_pi_bound a2 delta_eq_difference lv (h j).2.2.1 (h' j).2.2.1 ((h j).2.2.2.trans (h' j).2.2.2.symm)
    obtain ⟨γ, hγ⟩ := fin24_to_fin4_integer_table δ s1
    have : (Classical.epsilon fun v => (w, v, q.2) ∈ 𝒞, q.2) = fiber_action_on_point γ.1 q := Prod.ext (e'.trans (by
      rw [fiber_action_on_point, show q.1 = _ from e, ((fourier_transform_sum_b_identity v).2 fun j => (h j).2.2.1.1).2.2.1 γ.1 _ (r2 γ)]
      exact congrArg symmetric_block_matrix (funext fun j => hγ j ▸ s2 j))) rfl
    exact ⟨γ.1, eta2_over_eta3_cubed _ γ.2 _ hq (this ▸ hq'), Finset.mem_image.2 ⟨q.2, Finset.mem_filter.2
      ⟨f2 (h1 (h true).1) _ (b.root _ (h true).2.1), q.1, hq⟩, this⟩⟩
  · obtain ⟨v, e, h⟩ := sub p hp
    refine ⟨?_, (hD _ (h true).2.1).2⟩
    simp only [sum_deriv_f_eval, auxiliary_main, e, (fourier_transform_sum_b_identity _).1]
    exact ⟨(h _).2.2.1.1, (h _).2.2.1.1, (h _).2.2.1.2.1, (h _).2.2.1.2.1, (hD _ (h true).2.1).1, fun c =>
      ⟨(congrFun (h false).2.2.2 (some c)).symm, (congrFun (h true).2.2.2 (some c)).symm⟩⟩

theorem block_to_move_alt (choice_q_H_pi_bound : symplectic_action_axiom) (a2 : matrix_quadratic_form_bounds.differential_order) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (group_action_cocycle : good_uniformization_hypotheses.group_action_analytic_cocycle) (c0 : good_uniformization_hypotheses.eigenvalue_bound_set) (action_preserves_C : good_uniformization_hypotheses.field_ring_hom_injective_nonsingular_lift) (c2 : good_uniformization_hypotheses.connected_component_subgroup) (double_poly_map : good_uniformization_hypotheses.int_2x2_matrix) (p1 : linear_recurrence_and_polynomial_bounds.poly_q)
    (block_embed : linear_recurrence_and_polynomial_bounds.algebra_extension_step) (d1 : group_double_covering_embedding) (d2 : pairing_axiom) (pr : subgroup_lift_for_polynomials) (eqn : h_zero_set_characterization) (re : definable_lattice_transfer) (lt_def_2 : definable_set_for_groups) (op : embedding_continuity) : function_growth_property :=
    fun g M m n lv => by
  classical
  choose 𝓔 A_succ2_E1 E2 using eqn g M lv
  obtain ⟨-, ⟨𝒯, lv, hT⟩, -⟩ := lv
  obtain ⟨nat_matrix_to_real, R⟩ := re m
  obtain ⟨c, Eq⟩ := lt_def_2 n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_for_mvpoly (MvPolynomial.X (none : Option (separating_model_data g M)) ^ (8 * M ^ 2) - 1)).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_for_mvpoly f))
  refine ⟨n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real), fun L _ _ _ I c₀ t τ τ' S X Z T ξ ev N D one_point_weighted_sum_probabilistic_independence_bounds => ?_⟩
  have c0_prime_bound := D.two
  have monomial_to_poly : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + (k + 1) * nat_matrix_to_real) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := xi_i_in_T_span D.mod
  have galois_pullback_actions : 0 < 8 * M ^ 2 := by have := lv.1; positivity
  have approx_of_leq_R : ∀ j, cond j τ' τ ∈ symm_implies g ∧ rational_theta_series M (cond j τ' τ) c₀ ≠ 0 ∧
      growth_factor_growth_sequence_moments M c₀ (cond j τ' τ) = fun c => S (cond j I.u' I.u c) := fun j => j.rec
    ⟨D.loc.1, D.loc.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).1.symm⟩
    ⟨D.loc.2.1, D.loc.2.2.2.1, funext fun c => (D.loc.2.2.2.2.2 c).2.symm⟩
  have h_loc_nested := D.loc.2.2.2.2.1
  obtain ⟨one_le_y_x, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self c0_prime_bound).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : separating_model_data g M → Fin m) f h => R _ L S X _ Z T ξ ev N D.mod (c0_prime_bound.trans xl) xl
    (pow_mul X _ nat_matrix_to_real ▸ (monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds) _ (rank_preserved_under_injective_rename (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, field_extension_rational_function_closure, pointwise_has_witness⟩ := Eq L T D.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le c0_prime_bound fun i => ⟨D.mod.pos, by simpa using D.mod.hs i,
      norm_le_total_norm D.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have witt_index_inr_inr_inr_inl : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have h_mono_bound_4 := fun Y (h : X ^ (c + 1) ≤ Y) => ((integer_matrix_properties.X 0).mul pm_identity).mono (witt_index_inr_inr_inr_inl.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := ext_galois_basis block_embed op D.mod (Q := Q) (fun φ i => field_extension_rational_function_closure φ i _ (by
    simp [val_map_mul φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) galois_pullback_actions (sub_eq_zero.1 (by
      simpa using R I.u _ one_le_y_x (by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 lv.1.ne'
        simp only [map_sub, map_pow, rename_X, map_one, aeval_X, Option.elim, h_loc_nested, ex, sub_eq_zero]
        rw [← Complex.exp_nat_mul]
        convert Complex.exp_two_pi_mul_I using 2
        push_cast
        field_simp)))
  obtain ⟨T₀, nz_witness, h_t_prop_2⟩ := nz D.ty a1
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := double_poly_map g M 𝒯 lv c₀ T₀ ((hT _).2 nz_witness)
  have n0 : ∀ p ∈ family_of_points T ξ, eval p.1 (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 → ∀ j, ∀ c ∈ T₀, p.2 (cond j I.u' I.u c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j c hc
    obtain ⟨G, -, e⟩ := D.div
    rw [h1, eval_mul_X0_identity, map_mul, aeval_X, e, val_map_mul φ (a1 _) (aeval_in_subfield _ a1 G)] at h
    exact h2 _ ▸ h_t_prop_2 φ (left_ne_zero_of_mul (left_ne_zero_of_mul h)) j c hc
  have matrix_map_subtype := fun j => b.diophantine_union c0 action_preserves_C group_action_cocycle U (Γ := form_preservation_diophantine g M) (u1 ▸ inf_le_left) (by
    rw [double_submodule_via_product, triple_product_of_t_minus_one_is_zero]; exact fun _ h _ h' => equal_invariant_implies_gamma_twist choice_q_H_pi_bound a2 delta_eq_difference lv h h') ev_negation_identity
    (fun s o => o.elim (∏ c ∈ T₀, s (cond j I.u' I.u c))⁻¹ fun c => s (cond j I.u' I.u c)) fun p hp h => by
      have analytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      refine ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => analytic _).fun_inv
        (Finset.prod_ne_zero_iff.2 (n0 p hp.2 h j))) fun c => analytic _, ?_⟩
      obtain ⟨τ₁, h1, h2, h3⟩ := E2 c₀ (fun c => p.2 (cond j I.u' I.u c)) (fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (cond j I.u' I.u) f (y2 c₀ f hf) (by
          rw [aeval_rename, ← A_succ2_E1 c₀ _ (approx_of_leq_R j).1 (approx_of_leq_R j).2.1 f hf, (approx_of_leq_R j).2.2, ← h_loc_nested]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_phi_aeval φ a1, ← funext h2, val_phi_zero, aeval_rename] at this
        rw [← this, ← h_loc_nested, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)) ⟨T₀, nz_witness, n0 p hp.2 h j⟩
      rw [double_submodule_via_product, triple_product_of_t_minus_one_is_zero]
      exact ⟨_, canonical_element_in delta_eq_difference nz_witness.1 h1 h2 h3 (n0 p hp.2 h j)⟩
  rw [double_submodule_via_product, triple_product_of_t_minus_one_is_zero] at matrix_map_subtype
  have p0 : (matrix_to_complex fun i => val ev (T i), S) ∈ family_of_points T ξ := ⟨ev, rfl, fun i => (D.mod.eval_linear_map_equals_eval i).symm⟩
  have p1' : eval (matrix_to_complex fun i => val ev (T i)) (int_to_complex_polynomial (rename_polynomial_with_factor J)) ≠ 0 := fun h => q_bracket_bound (by
    rw [(mul_eq_zero.1 (D.mod.indep _ (h_mono_bound_4 Z ((monomial_to_poly (by omega)).trans one_point_weighted_sum_probabilistic_independence_bounds)) ((eval_mul_X0_identity _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  obtain ⟨𝒮, Γ, ρ, h1, h2⟩ := lift_concat choice_q_H_pi_bound a2 delta_eq_difference group_action_cocycle c0 c2 d1 d2 pr lv q_bracket_bound (size p1 (rank_preserved_under_injective_rename (h_mono_bound_4 _ le_rfl) _)
    (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self c0_prime_bound).le) (monomial_to_poly (Nat.le_add_right _ _))))
    ((p1 _ J _ _ pm_identity).1.trans (monomial_to_poly (by omega))) ev_negation_identity four_arg_typed_product (monomial_to_poly (by rw [Fintype.card_fin]; omega)) pointwise_has_witness b
    (fun p hp => ⟨hp.1.trans h_loc_nested, hp.2⟩) matrix_map_subtype (v₀ := fun j => restrict_upper (cond j τ' τ)) (s₀ := S) fun j =>
      ⟨p1', ⟨rfl, p0⟩, canonical_element_in delta_eq_difference nz_witness.1 (approx_of_leq_R j).1 (approx_of_leq_R j).2.1 (approx_of_leq_R j).2.2 (n0 _ p0 p1' j)⟩
  have fourier_transform_sum_b_identity := ((d2 g).2.2.2 fun j => restrict_upper (cond j τ' τ)).1
  exact ⟨J, 𝒮, Γ, ρ, h1, _, h2, rfl, (congrArg sym (fourier_transform_sum_b_identity false)).trans ((delta_eq_difference g).1 τ D.loc.1),
    (congrArg sym (fourier_transform_sum_b_identity true)).trans ((delta_eq_difference g).1 τ' D.loc.2.1), rfl⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.I
