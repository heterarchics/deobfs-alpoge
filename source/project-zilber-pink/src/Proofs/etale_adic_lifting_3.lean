import Proofs.regular_element_lifting
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.K filtration_structure_module_map_teichmuller_2.A filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition data_bundle_almost_complex_lattice_automorphic MvPolynomial
open Lie (is_good_transform)
open matrix_degree_bounded (multiplier_structure transpose_2 le_pow_base_bound)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
section
variable {p m : ℕ} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {U : presentation_data_pade_approximation_main p W m}
theorem element_divides_prime_power (h : p_adic_complete_regular p O) (q : (project_onto_lie_g p O).IsMaximal) {a : O} (n : a ≠ 0) : ∃ c, a ∣ (p : O) ^ c := by
  obtain ⟨i, hi⟩ := not_forall.1 (mt (krull_intersection_zero h) n)
  clear n
  induction i generalizing a with
  | zero => exact absurd (by simp) hi
  | succ i ih =>
    by_cases k : (p : O) ∣ a
    · obtain ⟨b, rfl⟩ := k
      exact (ih fun u => hi (pow_succ' (p : O) i ▸ mul_dvd_mul_left _ u)).elim fun c u => ⟨c + 1, pow_succ' (p : O) c ▸ mul_dvd_mul_left _ u⟩
    · exact ⟨0, (is_unit_of_not_dvd_maximal h q k).dvd⟩
variable (w : growth_condition_siegel_parabolic_covering p W)
include w
theorem lifting_existence_etale_adic_lifting (twisted_eval_hom : p_henselian_dual_basis) (un : valuation_power_of_prime) {φ} (o : compatible_lift_data p φ φ (RingHom.id O)) (z : U.S →+* O) {ι : Type} (V : ι → presentation_data_pade_approximation_main p W m)
    (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, parabolic_automorphism_structure U (V i) (π i) ∧ ∃ Q : Ideal (V i).S, Q.IsPrime ∧ Q.comap (π i) = (project_onto_lie_g p O).comap z) (s : Finset ι) :
    ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (j : O →+* T), compatible_lift_data p φ ψ j ∧ ∀ i ∈ s, ∃ y : (V i).S →+* T, y.comp (π i) = j.comp z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨O, _, φ, _, o, by simp⟩
  | insert i s _ ih =>
    obtain ⟨T, _, ψ, j, a, b⟩ := ih
    obtain ⟨c, Q, q_bracket_bound, pm_identity⟩ := h i
    obtain ⟨T', _, χ, k, y, d, f, -⟩ := un.1 p _ _ T (π i) w.1 (V i).pad ((twisted_eval_hom p W m U w).1 _ _ c) ψ (j.comp z) Q a.self q_bracket_bound (pm_identity.trans
      (le_antisymm (fun _ u => almost_complex_lattice_automorphic.weight_decomposition_data.span_t_le_R_one j u) fun r u => mem_span_singleton.2 (o.theta_image_set a _ (mem_span_singleton.1 u))))
    exact ⟨T', _, χ, _, a.comp d, (Finset.forall_mem_insert _ _ _).2 ⟨⟨y, f⟩, fun l u => (b l u).elim fun v e =>
      ⟨k.comp v, by rw [RingHom.comp_assoc, e, RingHom.comp_assoc]⟩⟩⟩
theorem constant_coeff_relation (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) {t : Fin m → R}
    (etale_and_subring : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ project_onto_lie_g p R, f.Etale ∧ ∀ i, f (X i) = mk _ (t i))
    (un : ∀ x x' : R →+* W, cell_lifting_data (project_onto_lie_g p W) x x' → (∀ i, x' (t i) = x (t i)) → x' = x) {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i) {κ : Type}
    (y : U.S →+* O) (pa : p_adic_complete_regular p O) (q : (project_onto_lie_g p O).IsMaximal) (v : κ → O) (𝒪 : (R →+* W) → (κ → W) → Prop) (i : ℕ)
    (h : ∀ f : MvPolynomial (R ⊕ κ) W, (∀ ξ o, 𝒪 ξ o → (p : W) ^ i ∣ eval (Sum.elim ξ o) f) →
      (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y.comp x) v)) (F : MvPolynomial κ U.S)
    (hF : ∀ z ∈ U.poly_degree_bound_structure, ∀ o, 𝒪 (z.comp x) o → (p : W) ^ i ∣ F.eval₂ z o) : (p : O) ^ i ∣ F.eval₂ y v := by
  obtain ⟨f, f1, f2⟩ := etale_and_subring
  obtain ⟨n, a, b, e1, e2⟩ := term_soudpy _ _ f f1
  obtain ⟨a, rfl⟩ := (Ideal.Quotient.mk_surjective (I := project_onto_lie_g p R)).comp_left a
  obtain ⟨b, rfl⟩ := (Ideal.Quotient.mk_surjective (I := project_onto_lie_g p R)).comp_left b
  have ev : ∀ {A : Type} [CommRing A] (z : U.S →+* A) (ξ : R →+* A) o, ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F).eval₂ z
      (Sum.elim ξ o) = (∑ l, z (x (a l)) * ξ (b l)) ^ i * F.eval₂ z o := fun z ξ o => by
    simp [eval₂_mul, eval₂_pow, eval₂_sum, eval₂_rename]
  have := cl p W m U w (R ⊕ κ) O y (Sum.elim (y.comp x) v) {o | ∃ ξ o', 𝒪 ξ o' ∧ o = (ξ ∘ t, Sum.elim ξ o')} i q (fun g u => by
    have := h (rename (Sum.elim (Sum.inl ∘ t) id) g) fun ξ o r => by
      rw [eval_rename, show Sum.elim ξ o ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (ξ ∘ t) (Sum.elim ξ o) from funext (by rintro (_ | _) <;> rfl)]
      exact u (ξ ∘ t, Sum.elim ξ o) ⟨ξ, o, r, rfl⟩
    rwa [eval₂_rename, show Sum.elim (y.comp x) v ∘ Sum.elim (Sum.inl ∘ t) id = Sum.elim (y ∘ U.t) (Sum.elim (y.comp x) v) from
      funext (by rintro (l | _); exacts [congrArg y (k l), rfl])] at this)
    ((∑ l, C (x (a l)) * X (.inl (b l))) ^ i * rename Sum.inr F) (by
      rintro _ ⟨ξ, o, r, rfl⟩ z s c
      have c : ∀ l, z (x (t l)) = ξ (t l) := fun l => (congrArg z (k l)).trans (congrFun c l)
      rw [ev]
      by_cases d : (p : W) ∣ ∑ l, z (x (a l)) * ξ (b l)
      · exact (pow_dvd_pow_of_dvd d i).mul_right _
      obtain rfl := un ξ (z.comp x) (fun g => (w.2.2.1.isPrime.mem_or_mem (Ideal.Quotient.eq_zero_iff_mem.1 (by
        simpa using e2 _ (mod_p_map (z.comp x)) (mod_p_map ξ) (ringHom_ext' (Subsingleton.elim _ _) fun l => by simp [f2, c]) (mk _ g)))).resolve_left
          fun u => d (mem_span_singleton.1 u)) c
      exact (hF z s o r).mul_left _)
  rw [ev] at this
  exact ((isUnit_of_isUnit_mod_p_pow pa.2 isUnit_one (by simpa using map_dvd_2 (y.comp x) (same_relation_implies_coprime_ratio.1 (by simpa using e1 : mk _ (∑ l, a l * b l) = mk _ 1)))).pow
    i).dvd_mul_left.1 this
end

variable {p : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {𝒞 : D.galois_descent_data_approximation_admissibility} [Fact p.Prime] {e : p_adic_data_structure D 𝒞 p} {N M : ℕ} {O : Type} [CommRing O] {a a' : partition_data e (3 * M)}
  {κ : sq_matrix D.n (contraction_like_map p)}
theorem valuation_divisibility_transfer {E₀} (r : triangular_group_structure e E₀) (c : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _) {j : e.W →+* O} {x x' Γ} (h : pairing_with_nu_definition e N a a' κ j x x' Γ)
    (i : ℕ) (f) (k : ∀ ξ index_map_2 Γ', lifting_condition_etale_adic_lifting N a' κ ξ index_map_2 Γ' → (p : e.W) ^ i ∣ val e a a' (.id _) ξ index_map_2 Γ' f) : (p : O) ^ i ∣ val e a a' j x x' Γ f :=
  h i f fun α y _ _ _ o t => by
    obtain ⟨-, ξ, index_map_2, _, _, _, _, -, rfl, rfl, -, rfl, -⟩ := double_coset_image r c m m' o t
    have := computable_pred_nat_dvd e.ι (k ξ index_map_2 _ ⟨α, y, o, t⟩)
    rwa [valuation_commutes_with_ring_hom, RingHom.comp_id] at this
theorem valuation_hypothesis_implies_concrete {ξ index_map_2 Γ} (h : lifting_condition_etale_adic_lifting N a' κ ξ index_map_2 Γ) : pairing_with_nu_definition e N a a' κ (.id _) ξ index_map_2 Γ := fun i f k => h.elim fun α h => h.elim fun y h =>
  divisibility_reflects_along_inclusion _ (by rw [valuation_commutes_with_ring_hom, map_pow, map_natCast]; exact k α y _ _ _ h.1 h.2)
theorem ring_hom_uniqueness_etale_adic_lifting (w : loc_global_hypotheses) (m : a ∈ e.𝒜 _) (x x' : a.R →+* e.W) (h : cell_lifting_data (project_onto_lie_g p e.W) x x') (k : ∀ i, x' (a.t i) = x (a.t i)) : x' = x :=
  (modulus_exponent_shifted.lift_existence_hensel_lift_isometry_admissibility_2 e m).elim fun _ l => ((modulus_exponent_shifted.lift_trivial_congruence e m l).etale_and_subring _ _ (option_degree_weight w e.toLoc).2.1.2 (Ideal.mem_span_singleton_self _) x _
    fun i => modulus_exponent_shifted.reflexivity_of_relation x (a.t i)).unique ⟨h, k⟩ ⟨modulus_exponent_shifted.reflexivity_of_relation x, fun _ => rfl⟩
def property_val_divisibility : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {_ _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ (O : Type) [CommRing O] (j : e.W →+* O) x x' Γ, p_adic_complete_regular p O →
  (project_onto_lie_g p O).IsMaximal → pairing_with_nu_definition e N a a' κ j x x' Γ → e7_structure e a' j x'
theorem main_inductive_hypothesis_established (w : loc_global_hypotheses) (term_soudpy : etale_standard_property) (cl : auxiliary_condition_c) (quarter_min : theta_functoriality) (twisted_eval_hom : p_henselian_ring_conditions) (nb : m_def_7) (scaling_factor_existence : group_assignment_family) : property_val_divisibility := Q_from_P_via_transfer nb <| Q_from_P_via_transfer scaling_factor_existence <|
    Q_holds_for_large_primes fun D _ p _ e _ h3 _ ⟨E₀, scaling_factor_existence⟩ _ nb M c a m a' m' N κ O _ j x x' Γ pa q h => by
  have option_degree_weight := option_degree_weight w e.toLoc
  obtain ⟨B, _, i, y, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly⟩ := quarter_min p _ a'.R (MvPolynomial (Fin e.s.m) e.W) _ hasDerivAt_product_scaled ⟨a'.list_to_fin_function, a'.exists_compl_x⟩ (etale_eval2_hom_property a'.etale_and_subring)
    (MvPolynomial.map (Int.castRingHom _)) (IsRegular.of_ne_zero fun z => option_degree_weight.2.1.1.ne_zero (C_eq_zero.1 ((map_natCast C p).trans z)))
  let U : p_ring e := ⟨B, i.comp C, fun l => i (X l), bound_iterated, by
    rwa [show eval₂Hom (i.comp C) (fun l => i (X l)) = i from ringHom_ext (by simp) (by simp)]⟩
  obtain ⟨z, ⟨integer_matrix_one, rfl⟩, -⟩ := block_matrix_assembly O (eval₂Hom j fun l => x' (a'.t l)) x' pa.2 (ringHom_ext' (Subsingleton.elim _ _) (by simp))
  obtain rfl : z.comp U.j = j := RingHom.ext fun r => (DFunLike.congr_fun integer_matrix_one _).trans (eval₂Hom_C _ _ r)
  obtain ⟨s, ε, V, π, c1, c2⟩ := finite_cover_of_adic_algebras option_degree_weight twisted_eval_hom U
  obtain ⟨l, u⟩ := c1 O z pa q
  by_contra n
  refine q.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton.2 ?_) u)
  simpa using constant_coeff_relation option_degree_weight term_soudpy cl a'.etale_and_subring (ring_hom_uniqueness_etale_adic_lifting w m') (U := U) (x := y) (fun l => by simpa using DFunLike.congr_fun card_le_two_pow_T (X l)) z pa q Empty.elim
    (fun index_map_2 _ => ∃ ξ Γ', lifting_condition_etale_adic_lifting (a := a) N a' κ ξ index_map_2 Γ') 1 (fun f k => by
      have := valuation_divisibility_transfer scaling_factor_existence c m m' h 1 (rename (Sum.elim (.inr ∘ .inl) Empty.elim) f) fun ξ index_map_2 Γ' o => by
        rw [val, eval₂_rename, Sum.comp_elim]; exact k index_map_2 _ ⟨ξ, Γ', o⟩
      rwa [val, eval₂_rename, Sum.comp_elim, Subsingleton.elim (_ ∘ Empty.elim) Empty.elim] at this) (C (ε l)) fun v v0 _ ⟨_, _, _, _, _, t⟩ => by
      rw [eval₂_C, pow_one]
      by_contra d
      obtain ⟨v', rfl⟩ := (c2 l).2.2 _ v option_degree_weight.2.1.2 (is_unit_of_not_dvd_maximal option_degree_weight.2.1 option_degree_weight.2.2.1 d)
      obtain ⟨z', rfl⟩ := (c2 l).2.2 _ z pa.2 u
      obtain ⟨-, -, E, E', -, o, -⟩ := t
      refine n ⟨_, _, _, o, fun r k => (((nb M c a' m').1 r k).2 _ (V l).j ((π l).comp y) (V l).pad (c2 l).2.1).imp fun g hg => ⟨?_, ?_⟩⟩
      · exact congrArg e.ι ((DFunLike.congr_fun (((c2 l).1.pair_element v').symm.trans v0) g).symm.trans (congrArg v' hg))
      · exact (congrArg z' hg).symm.trans (DFunLike.congr_fun ((c2 l).1.pair_element z') g).symm
def zero_block_matrix : Prop := uniformly_eventually_holds_p_adic_valuation_galois_2 fun {D _ p _} e _ => uniform_over_coprime e fun {L} a => ∀ a₁ ∈ e.𝒜 L, ∀ a₂ ∈ e.𝒜 L, ∀ N, ∀ κ₁ ∈ unit_approximation_set D p 3, ∀ κ₂ ∈ unit_approximation_set D p 3,
  ∀ (U : p_ring e) x x₂ Γ, pair_nb_condition a N a₂ κ₂ U x x₂ Γ → ∀ z ∈ U.poly_degree_bound_structure, ∀ x₁ Γ₁ g, IsUnit g → Γ.map z = g * Γ₁ → lifting_condition_etale_adic_lifting N a₁ κ₁ (z.comp x) x₁ Γ₁ →
    pairing_with_nu_definition e 0 a₁ a₂ (κ₂ * κ₁⁻¹) (.id _) x₁ (z.comp x₂) g
theorem Q_a_le_J (theta_specialization : adic_lifting_and_extension_condition) (on : column_operation_step) : zero_block_matrix := Q_from_P_via_transfer theta_specialization <| Q_from_P_via_transfer on <|
    Q_holds_for_large_primes fun D C p _ e _ h3 _ on _ theta_specialization M countable_mv_polynomial a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₂ Γ F₂ z s x₁ Γ₁ g u eg ⟨α, y, o, t⟩ => by
  obtain ⟨α₂, y₂, -, t₂⟩ := (theta_specialization M countable_mv_polynomial a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (inclusion_comp_simplification s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, one_le_I_one, -, -, -, n0_mul_pow_three_le_no⟩ := id o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := existence_of_scaling_element_pade_approximation_main (fun _ => modular_set_implies_condition k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [unique_idempotent_eigenvalue_bounds h3 l v' v, RingHom.coe_comp, ← Matrix.map_map, eg, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul,
    ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _ ((on N β ⟨d, cd, hb⟩).1 α o t1 (equivalence_mod_three l k₁ t))
    ⟨equivalence_mod_three l k₂ t₂, M, countable_mv_polynomial, a, m, a₂, m₂, U, x, x₂, _, F₂.congr_pred (relation_M_symmetric s2), z, s, relation_invariant_under_field_extension (relation_M_symmetric s2) t₂⟩
    M countable_mv_polynomial a₁ m₁ M countable_mv_polynomial a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map e.ι.mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [hom_composition_action, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no] at v₂
  refine valuation_hypothesis_implies_concrete ⟨int_vec_to_rat γ, _, antitone_relation_membership cd hb' k, unit_for k, ?_, E₁, E₂, invariance_under_factorization one_le_I_one n0_mul_pow_three_le_no ▸ v₁, v₂, ?_⟩
  · have := rel_mul_right (integral_iff_unit_everywhere.1 k₁.2.2) (relation_M_transitive (rel_mul_left (fun _ => base_element_satisfies_condition γ) (relation_M_symmetric t2)) (map_preserves_multiplication_p_adic_valuation_galois_2 (p := p) (int_vec_to_rat γ) α ▸ s2))
    rwa [mul_assoc, right_inverse_in_units_set h3 k₁.1, mul_one] at this
  · have := congrArg (fun x : symplectic_change_of_basis e => x * le_pow_base_bound α⁻¹) w₂
    simp only [mul_integral_extension_automorphism_4, Matrix.mul_assoc, unit_mul_inv_eq_one_sieve_and_relation_foundation t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end almost_complex_lattice_automorphic.pade_approximation_main.is_symplectic_form
