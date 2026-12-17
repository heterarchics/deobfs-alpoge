import Proofs.equiv_polynomial_axioms
import Proofs.bounded_integral_element
import Proofs.polynomial_substitution_idioms
import Proofs.valuation_root_coefficient_bounds
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module derivation_frame_existence derivation_frame_existence.primcodable_structure
open Fintype (card)
namespace ideal_saturation_main_theorems.E
namespace bounded_degree_and_evaluation_matrix
open linear_forms_and_integrality_conditions (fin_prod_equiv_pair sign_of_bool commute_with_ring_hom)
attribute [local irreducible] column_degree_d_exponent_finset
variable {s N d e : ℕ} (c : ℕ) (ζ : Fin e → tree_node_tree_pullback_submodule s N → Fin (d + 1))
def index_encoding (d : ℕ) : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N) → ℕ := Sum.elim (fun _ => d) fun _ => c * (d - 1)
section
variable {A B : Type} [CommRing A] [CommRing B] (F : approximate_eigen_valuation s N A)
def rho_mul_inv_eq_one : Matrix (Fin N × Fin N) (Fin e) A := .of fun r t => eval (fun q => ((ζ t q : ℕ) : A)) (commute_with_ring_hom F r)
def has_transition := sign_of_bool c fun t => fin_prod_equiv_pair F fun q => ((ζ t q : ℕ) : A)
theorem F_maps_I_to_I (ψ : A →+* B) : rho_mul_inv_eq_one ζ (map ψ F) = (rho_mul_inv_eq_one ζ F).map ψ ∧ ∀ n, growack_properties_imply_nullstellensatz_bound (has_transition c ζ (map ψ F)) n e = (growack_properties_imply_nullstellensatz_bound (has_transition c ζ F) n e).map ψ := by
  have z : ∀ t, (ψ ∘ fun q => ((ζ t q : ℕ) : A)) = fun q => ((ζ t q : ℕ) : B) := fun t => funext fun q => map_natCast ψ _
  refine ⟨Matrix.ext fun r t => ?_, fun n => Matrix.ext fun α p => ?_⟩
  · rw [Matrix.map_apply, rho_mul_inv_eq_one, rho_mul_inv_eq_one, Matrix.of_apply, Matrix.of_apply, ← linear_forms_and_integrality_conditions.eval_commutes_with_map_polynomial_map_commutes_and_substitution, z]
  · simp only [Matrix.map_apply, growack_properties_imply_nullstellensatz_bound, Matrix.of_apply, has_transition, ← coeff_map, map_mul, map_monomial, map_one, linear_forms_and_integrality_conditions.map_commutes_with_multivariate_construction, linear_forms_and_integrality_conditions.map_commutes_with_construction_polynomial_map_commutes_and_substitution, z]
variable {F}
theorem hom (o : auxiliary_data_spectral_sl2_analytic) (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) (j) : (has_transition c ζ F j).IsHomogeneous (index_encoding c d j) := by
  have a : ∀ z, (fin_prod_equiv_pair F z).IsHomogeneous d := fun z => (mem_homogeneousSubmodule d _).1 (Submodule.span_le.2 (Set.range_subset_iff.2 fun β =>
    (mem_homogeneousSubmodule d _).2 (((o.logHeight_sum_bound s N d).2 A F h).1 β)) (linear_forms_and_integrality_conditions.aeval_substitution_in_span h z))
  obtain j | j := j
  · rw [has_transition, sign_of_bool, index_encoding, Sum.elim_inl, Sum.elim_inl]
    exact a _
  · rw [has_transition, sign_of_bool, index_encoding, Sum.elim_inr, Sum.elim_inr]
    exact (o.gen N A _ _).2.2.1 d c (fun _ => a _) _ _
end
section
variable {k : Type} [Field k] {F : approximate_eigen_valuation s N k} (subring_of_pairs : bounded_by_Q) (coeff_map_sum : ζ.Surjective) (pair_zero_eq_eq : (d.factorial : k) ≠ 0) (h : support_bounded_by_degree_ideal_saturation_main_theorems d F)
include subring_of_pairs coeff_map_sum pair_zero_eq_eq h
theorem nondegenerate_kernel_trivial {I : _} (n : (jacobian_coefficient_matrix I F).det ≠ 0) (y : Fin N × Fin N → k) (z : ∀ t, ∑ r, rho_mul_inv_eq_one ζ F r t * y r = 0) : y = 0 := by
  have e : matrix_differential_operator_ideal_saturation_main_theorems (.of fun i j => y (i, j)) F = ∑ r : Fin N × Fin N, C (y r) * commute_with_ring_hom F r := by
    simp only [matrix_differential_operator_ideal_saturation_main_theorems, commute_with_ring_hom, Finset.mul_sum, ← Fintype.sum_prod_type', Matrix.of_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  have q := (subring_of_pairs s N d k _ pair_zero_eq_eq (additive_map_vanishes_on_closure h (.of fun i j => y (i, j)))).1 (coeff_map_sum.forall.2 fun t => by
    simp only [e, map_sum, map_mul, eval_C, mul_comm (y _)]
    exact z t)
  exact Matrix.eq_zero_of_mulVec_eq_zero n (funext fun r => (etale_lifting.co (.of fun i j => y (i, j)) F I r).symm.trans (by rw [q]; rfl))
theorem not_algebraically_dependent (r : frobenius_energy_measure c (logHeight_sum_bound d F)) (K : Type) [Field K] (φ : k →+* K) (x : Fin N → K) : ¬ is_pull_family (gen (has_transition c ζ F)) φ x := fun o => by
  have a : ∀ β, logHeight_sum_bound d F β ∈ Submodule.span k (Set.range fun t => fin_prod_equiv_pair F fun q => ((ζ t q : ℕ) : k)) := fun β =>
    Submodule.span_mono (Set.range_subset_iff.2 (coeff_map_sum.forall.2 fun t => Set.mem_range.2 ⟨t, by rw [build_triple, fin_prod_equiv_pair]⟩)) ((subring_of_pairs s N d k F pair_zero_eq_eq h).2 β)
  choose w hw using fun β => (Submodule.mem_span_range_iff_exists_fun k).1 (a β)
  have m : ∀ j, has_transition c ζ F j ∈ gen (has_transition c ζ F) := fun j => Ideal.subset_span ⟨j, rfl⟩
  obtain ⟨ι, κ, n⟩ := r K φ x ⟨o.1, fun f hf => o.2 f ((Ideal.span_le.2 (Set.range_subset_iff.2 fun β => hw β ▸
    sum_mem fun t _ => Submodule.smul_of_tower_mem _ _ (m (.inl t))) : _ ≤ gen (has_transition c ζ F)) hf)⟩
  have := linear_forms_and_integrality_conditions.det_of_subfield_matrix (gen (has_transition c ζ F)) (fun a t => C (w (ι a) t)) (fun t b => pderiv (κ b) (fin_prod_equiv_pair F fun q => ((ζ t q : ℕ) : k))) fun ι => m (.inr (ι, κ))
  simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
  exact n (o.2 _ this)
end
theorem scaled_tau_function {K : Type} [Field K] {F : approximate_eigen_valuation s N K} {b u : ℕ} {T : ℝ} (t : 2 ≤ T) (h : bounded_poly_property b T u F) (u1 : 1 ≤ u) (a1 : card (tree_node_tree_pullback_submodule s N) ≤ u) (a2 : c ≤ u) (a3 : c.factorial ≤ u)
    (a_le_t_minus_invR_times_J_with_Q : d ≤ u) (iterated_double_bound_ackermann_five : s + 1 ≤ u) (iterate_ack_four_le_ack_six : e ≤ u) : (∀ r j, cost_structure b T (24 * u ^ 4) (rho_mul_inv_eq_one ζ F r j)) ∧ ∀ α p, cost_structure b T (24 * u ^ 4) (growack_properties_imply_nullstellensatz_bound (has_transition c ζ F) (fun j => e - index_encoding c d j) e α p) := by
  obtain ⟨p1, p2, main_composite_result_height_bounds, primrec2_pair_fst⟩ := arr_2 u1 a1 a2 a3
  have z : ∀ j q, cost_structure b T u ((ζ j q : ℕ) : K) := fun j q => cost_structure.padic_alg_cl_nat_cast t ((ζ j q).is_le.trans a_le_t_minus_invR_times_J_with_Q)
  have l := fun j => h.sub_2 t (m := u) (G := fun q => if q.1 = 0 then X q.2 else C ((ζ j q : ℕ) : K)) fun q => by
    split_ifs
    exacts [bounded_poly_property.X t _ u1, bounded_poly_property.product_powers (α := 0) (fun _ => Nat.zero_le _) (z j q)]
  have l' : ∀ j, bounded_poly_property b T (11 * u ^ 4) (has_transition c ζ F j) := Sum.forall.2 ⟨fun j => (l j).up t p2, fun j => (bounded_poly_property.det t fun i m => (l (j.1 i)).shift_deriv t (j.2 m)).up t main_composite_result_height_bounds⟩
  exact ⟨fun r j => ((bounded_poly_property.G_sum t (m := u) (((Fintype.card_fin _).trans_le iterated_double_bound_ackermann_five).trans Nat.lt_two_pow_self.le) fun i => (bounded_poly_property.X t _ u1).mul (h.shift_deriv t _)).ev t (z j)).up t primrec2_pair_fst,
    fun α p => (((bounded_poly_property.product_powers (k := u) (fun v => (antidiag_component_le_degree p.2 v).trans ((Nat.sub_le _ _).trans iterate_ack_four_le_ack_six)) (cost_structure.one_2 t)).mul (l' p.1)).eval_tuple t _).up t (by omega)⟩
theorem morphism_composition_predicate_morphism_family_closure (k : closure_under_arithmetic) {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) : ∃ c, Computable c ∧ ∀ σ, ∃ e u p m, e = f (σ * σ + σ) + (σ + 1) ^ (σ * σ + σ) + (σ * σ + σ) ∧
    u = e + σ.factorial ∧ p = (e + 1) ^ σ ∧ m = e + e + p + (e + p * p) * p ∧ c σ = g m * (1 + 1) + (0 + (u * (24 * u ^ 4) + 1)) + 1 + (e + e + 1 + m * m + m * m) := by
  have add := fun {f g} a b => ((k f g).2 a b).1
  have mul := fun {f g} a b => ((k f g).2 a b).2.1
  have pow := fun {f g} a b => ((k f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  have n := @Computable.const ℕ ℕ _ _
  have a := add (mul i i) i
  have e := add (add (hf.comp a) (pow (add i (n 1)) a)) a
  have u := add e ((k _ _).2 i i).2.2.2
  have p := pow (add e (n 1)) i
  have m := add (add (add e e) p) (mul (add e (mul p p)) p)
  exact ⟨_, add (add (add (mul (hg.comp m) (n (1 + 1))) (add (n 0) (add (mul u (mul (n 24) (pow u (n 4)))) (n 1)))) (n 1))
    (add (add (add (add e e) (n 1)) (mul m m)) (mul m m)), fun σ => ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩
end bounded_degree_and_evaluation_matrix
open bounded_degree_and_evaluation_matrix in
theorem main_implication_main_implication_chain_5_4 : auxiliary_data_spectral_sl2_analytic → environment_bundle → homogeneous_generation_property_main_implication_chain_5 → matrix_inverse_bound → bounded_by_Q → integral_solution_existence_computable_height_bounds_4 := by
  rintro o option_elim_commutes_with_ring_hom ⟨f, hf, fin2_to_int_embedding⟩ ⟨g, hg, d_tau_bound_inequality⟩ subring_of_pairs
  obtain ⟨C₀, hC, k⟩ := morphism_composition_predicate_morphism_family_closure option_elim_commutes_with_ring_hom.closure_under_arithmetic_2 hf hg
  refine ⟨C₀, hC, fun σ s N n d a b K _ _ F sz _ holds_commutation_under_algebra_map M H M0 H1 sF go => ?_⟩
  obtain ⟨e, u, p, m, he, hu, hp, hm, hc⟩ := k σ
  have cN : N - (n + 1) ≤ σ := by omega
  generalize N - (n + 1) = c at go cN ⊢
  generalize C₀ σ = C' at hc ⊢
  have v1 : card (tree_node_tree_pullback_submodule s N) ≤ σ * σ + σ := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← add_one_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  have v2 : (d + 1) ^ card (tree_node_tree_pullback_submodule s N) ≤ (σ + 1) ^ (σ * σ + σ) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) v1)
  have v3 : 0 < (σ + 1) ^ (σ * σ + σ) := by positivity
  have bound_g_by_beta_J : c.factorial ≤ σ.factorial := Nat.factorial_le cN
  have height_one_spectrum_at_five : ∀ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), index_encoding c d j ≤ σ * σ + σ := Sum.forall.2 ⟨fun _ => (by omega : d ≤ _),
    fun _ => (Nat.mul_le_mul cN (by omega : d - 1 ≤ σ)).trans le_self_add⟩
  have v6 : ∀ x ≤ e + 1, ∀ y ≤ σ, x ^ y ≤ p := fun x a y b => hp ▸ (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) b)
  have colon_bound_2 : ∀ x ≤ e, card (monomial_map_structure N x) ≤ p := fun x a => (main_result_3_2 _ fun α h => antidiag_component_le_degree ⟨α, h⟩).trans (v6 _ (by omega) _ (by rw [Fintype.card_fin]; omega))
  have colon_bound : ∀ α ∈ F.support, ∀ v, α v ≤ d := fun α h v =>
    (Finset.single_le_sum (f := fun i => α (v.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v.2)).trans_eq (etale_lifting.mem_multidegree_iff_sum.1 (holds_commutation_under_algebra_map.additive_map_vanishes_on_closure h) v.1)
  have h_triple_bound := (main_result_3_2 _ colon_bound).trans v2
  have period_matrix_col0 : card (Fin N × Fin N) + card (Fin e) ≤ m := by
    have : N * N ≤ σ * σ := Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have period_matrix_col1 : card (monomial_map_structure N e) + card (Σ j : Fin e ⊕ (Fin c → Fin e) × (Fin c → Fin N), monomial_map_structure N (e - index_encoding c d j)) ≤ m := by
    rw [Fintype.card_sigma, hm]
    refine add_le_add ((colon_bound_2 e le_rfl).trans le_add_self) ((Finset.sum_le_card_nsmul _ _ _ fun j _ => colon_bound_2 _ (Nat.sub_le _ _)).trans (Nat.mul_le_mul_right p ?_))
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact add_le_add le_rfl (Nat.mul_le_mul (v6 _ (by omega) _ cN) (v6 _ (by omega) _ cN))
  obtain ⟨ε⟩ := Function.Embedding.nonempty_of_card_le (α := tree_node_tree_pullback_submodule s N → Fin (d + 1)) (β := Fin e) (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; omega)
  obtain ⟨ζ, coeff_map_sum⟩ : ∃ ζ : Fin e → tree_node_tree_pullback_submodule s N → Fin (d + 1), ζ.Surjective := ⟨_, Function.invFun_surjective ε.injective⟩
  obtain ⟨t, β, index_three, block_count_from_fintype, ex⟩ := lift_to_extended_index (u := u) H1 (by omega) (by omega) (fun α h v => (colon_bound α h v).trans (by omega)) sF
  obtain ⟨s1, s2⟩ := scaled_tau_function c ζ t ex (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have un : ∀ O : ValuationSubring K, O.valuation ((M * d.factorial : ℕ) : K) = 1 → O.valuation (M : K) = 1 ∧ (d.factorial : IsLocalRing.ResidueField O) ≠ 0 := fun O h => by
    have q : IsUnit ((M : O) * (d.factorial : O)) := (O.valuation_eq_one_iff _).2 (by simpa using h)
    exact ⟨by simpa using (O.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left q), by simpa using ((isUnit_of_mul_isUnit_right q).map (IsLocalRing.residue O)).ne_zero⟩
  have mu : ∀ (O : ValuationSubring K) (F₀ : approximate_eigen_valuation s N O), map O.subtype F₀ = F → support_bounded_by_degree_ideal_saturation_main_theorems d (map (IsLocalRing.residue O) F₀) := fun O F₀ q =>
    (support_map_subset _ _).trans ((support_map_of_injective F₀ O.subtype_injective).ge.trans (q ▸ holds_commutation_under_algebra_map.additive_map_vanishes_on_closure :))
  have T1 : 1 ≤ ((2 * H) ^ u) ^ (24 * u ^ 4) := one_le_pow₀ (by linarith)
  have exp_half_product := Nat.mul_pos M0 d.factorial_pos
  obtain ⟨B₁, e1, r1⟩ := d_tau_bound_inequality m _ _ K (rho_mul_inv_eq_one ζ F) _ _ period_matrix_col0 exp_half_product T1 (fun i j => (s1 i j).size index_three block_count_from_fintype) fun O h => by
    obtain ⟨F₀, q, -, I, n⟩ := go O (un O h).1
    rw [← q, (F_maps_I_to_I c ζ F₀ _).1]
    refine sqrt_2 O _ ?_
    rw [← (F_maps_I_to_I c ζ F₀ _).1]
    refine nondegenerate_kernel_trivial ζ subring_of_pairs coeff_map_sum (un O h).2 (mu O F₀ q) (I := I) ?_
    rw [((o.matrix_substitution_polynomial s N O F₀).2.2.2.2.2.1 _ _).2.2.1]
    exact (RingHom.map_det _ _).symm.trans_ne (n.map (IsLocalRing.residue O)).ne_zero
  obtain ⟨B₂, e2, r2⟩ := d_tau_bound_inequality m _ _ K (growack_properties_imply_nullstellensatz_bound (has_transition c ζ F) (fun j => e - index_encoding c d j) e) _ _ period_matrix_col1 exp_half_product T1 (fun i j => (s2 i j).size index_three block_count_from_fintype) fun O h => by
    obtain ⟨F₀, q, rk, -⟩ := go O (un O h).1
    rw [← q, (F_maps_I_to_I c ζ F₀ _).2]
    refine sqrt_2 O _ ?_
    rw [← (F_maps_I_to_I c ζ F₀ _).2]
    have hm := hom c ζ o (mu O F₀ q)
    obtain ⟨⟨τ, -, hτ⟩, -⟩ := o.logHeight_sum_bound s N d
    replace rk := (((o.gen N O _ _).2.2.2 _ (IsLocalRing.residue O)).2.2.1 c).1 rk
    rw [show span_2 (IsLocalRing.residue O) (logHeight_sum_bound d F₀) = logHeight_sum_bound d (map (IsLocalRing.residue O) F₀) from funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [span_2, hτ, coeff_map, coeff_map, hτ]] at rk
    exact transition_matrix_injective _ _ fun α => (((o.gen N _ _ _).2.1 _ hm).2.2 _ (fin2_to_int_embedding _ N (by omega) _ _ _ _ (fun j => ⟨hm j, height_one_spectrum_at_five j⟩) (not_algebraically_dependent c ζ subring_of_pairs coeff_map_sum (un O h).2 (mu O F₀ q) rk) e (by omega) _
      (isHomogeneous_monomial _ (equiv_fin_to_finsupp.1 α.2))) e (isHomogeneous_monomial _ (equiv_fin_to_finsupp.1 α.2))).imp fun _ x => ⟨fun j => (x.1 j).1, x.2⟩
  obtain ⟨y, parameter_y_at_least_one, y2⟩ := finite_set_enumerable (c := C') (Sum.elim (Sum.elim (fun α : F.support => F.coeff α) fun i : Fin (d + 1) => ((i : ℕ) : K))
    (Sum.elim (Function.uncurry B₁) (Function.uncurry B₂))) (by
      have x1 := Nat.mul_le_mul (le_add_self.trans period_matrix_col0) (le_self_add.trans period_matrix_col0)
      have C0prime_lower_bound := Nat.mul_le_mul (le_add_self.trans period_matrix_col1) (le_self_add.trans period_matrix_col1)
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod (Sigma _), Fintype.card_fin (d + 1)]
      omega)
  refine ⟨e, by omega, y, ⟨fun α => or_iff_not_imp_left.2 fun q => parameter_y_at_least_one (.inl (.inl ⟨α, mem_support_iff.2 q⟩)), fun t q => ((ζ t q : ℕ) : K), fun r t => B₁ t r,
    fun t => ⟨fun q => .inr (parameter_y_at_least_one (.inl (.inr (ζ t q)))), fun r => .inr (parameter_y_at_least_one (.inr (.inl (t, r))))⟩, linear_forms_and_integrality_conditions.matrix_inverse_iff_entrywise_inverse.2 fun r r' => ?_, fun l => ⟨_, fun j => ⟨(quadratic_limit_function _).totalDegree_le.trans
      (Nat.sub_le _ _), fun γ => (coeff_of_monomial_sum_in_range _ γ).imp_right fun ⟨β, q⟩ => q ▸ parameter_y_at_least_one (.inr (.inr (⟨j, β⟩, _)))⟩, X_pow_eq_monomial.trans (lift_matrix_equation _ _ (fun j => ⟨hom c ζ o holds_commutation_under_algebra_map.additive_map_vanishes_on_closure j,
        Nat.sub_add_cancel ((height_one_spectrum_at_five j).trans (by omega))⟩) e2 ⟨.single l e, equiv_fin_to_finsupp.2 (Finsupp.degree_single _ _)⟩)⟩⟩, fun i => ?_⟩
  · simpa only [Matrix.mul_apply, Matrix.one_apply, rho_mul_inv_eq_one, Matrix.of_apply, mul_comm, eq_comm] using congrFun (congrFun e1 r') r
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  generalize |(discr K : ℝ)| = D at r1 r2 D1 ⊢
  have ideal_dimension_formula := one_le_mul_of_one_le_of_one_le H1 D1
  have G2 := one_le_mul_of_one_le_of_one_le T1 D1
  have field_torsion_bound := le_mul_of_one_le_right (zero_le_one.trans H1) D1
  have form_preservation_diophantine := le_mul_of_one_le_left (zero_le_one.trans D1) H1
  have R : 1 ≤ finrank ℚ K := finrank_pos
  have l1 : ((2 * H) ^ u) ^ (24 * u ^ 4) * D ≤ mollified_bound (0 + (u * (24 * u ^ 4) + 1)) (finrank ℚ K) (H * D) := by
    refine le_trans ?_ (option_elim_commutes_with_ring_hom.computable_height_bound_3 0 0 _ 0 _ _ 0 R ideal_dimension_formula).2.2.2.2.1
    rw [mollified_bound, pow_zero, pow_one, ← pow_mul, pow_succ (2 * (H * D))]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith) (by linarith) (by positivity)
  have sum_type_cardinality_bound := (((option_elim_commutes_with_ring_hom.computable_height_bound_3 (g m) _ _ _ 0 _ _ R G2).2.2.1 le_rfl le_rfl l1).trans ((option_elim_commutes_with_ring_hom.computable_height_bound_3 (g m) _ _ _ 1 _ 0 R ideal_dimension_formula).2.2.2.2.2.2.1 (one_mul _).ge).1).trans
    ((option_elim_commutes_with_ring_hom.computable_height_bound_3 _ C' _ _ 0 _ _ R ideal_dimension_formula).2.2.1 (by omega) le_rfl le_rfl)
  have H1_pi_plus_terms_le_exp_T := ((le_mul_of_one_le_right (zero_le_one.trans T1) D1).trans (option_elim_commutes_with_ring_hom.computable_height_bound_3 (g m) 0 _ 0 0 _ 0 R G2).1).trans sum_type_cardinality_bound
  have cp_log_q_times_H1_pi_le_q_times := (arr_2 (u := u) (by omega) le_rfl le_rfl le_rfl).1
  have natural_transform_pullback_morphism : ∀ j ≤ d, size_bound_class (mollified_bound C' (finrank ℚ K) (H * D)) (j : K) ∧ exists_nonvanishing_homogeneous (M * d.factorial) fun O : ValuationSubring K => (j : K) ∈ O := fun j h =>
    ⟨iterated_tower_bounds.mono ((cost_structure.padic_alg_cl_nat_cast t (by omega)).size index_three block_count_from_fintype) H1_pi_plus_terms_le_exp_T, fun O _ => natCast_mem O j⟩
  obtain q | ⟨(α | j) | x | x, q⟩ := y2 i
  · rw [q, ← Nat.cast_zero]
    exact natural_transform_pullback_morphism 0 d.zero_le
  all_goals rw [← q]
  · exact ⟨iterated_tower_bounds.mono (sF α) (field_torsion_bound.trans (option_elim_commutes_with_ring_hom.computable_height_bound_3 C' 0 _ 0 0 _ 0 R ideal_dimension_formula).1), fun O h => (go O (un O h).1).elim fun F₀ x =>
      Set.mem_of_eq_of_mem ((congrArg (·.coeff α.1) x.1).symm.trans (coeff_map _ _ _)) (F₀.coeff α.1).2⟩
  · exact natural_transform_pullback_morphism j j.is_le
  · exact ⟨iterated_tower_bounds.mono (r1 _ _).1 sum_type_cardinality_bound, (r1 _ _).2⟩
  · exact ⟨iterated_tower_bounds.mono (r2 _ _).1 sum_type_cardinality_bound, (r2 _ _).2⟩
end ideal_saturation_main_theorems.E
