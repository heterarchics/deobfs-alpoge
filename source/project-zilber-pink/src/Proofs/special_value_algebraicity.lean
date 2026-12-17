import Proofs.bounded_closure_vanishing
import Proofs.fibonacci_growth_bounds
import Proofs.matrix_entry_bound
import Proofs.cayley_transform_lie_construction
import Proofs.integer_inverse_pair
import Proofs.eigenvalue_submodule_map

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M.factorization_of_derivative
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius Matrix fast_growing_bounds_algebraic.K fast_growing_bounds_algebraic.tower_exp_and_integral_bounds almost_complex_lattice_automorphic.valuation_integral_closure_convergence.differential_matrix_data
open matrix_degree_bounded (multiplier_structure toroidal_decomposition_data map_int_to_rat transpose_2)
open scoped Classical

theorem expression_node_count {s : Sc} {n b i : ℕ} (w : List (sq_matrix n ℚ)) (h : ∀ α ∈ w, neighborhood_structure b α) [K.sc_reaches_class s n i] [K.sc_reaches_class s b i] [K.sc_reaches_class s w.length i] : neighborhood_structure (s.tower_10_pow_100 (i + 7)) w.prod := by
  let A : sq_matrix n ℚ → sq_matrix n ℤ := fun α => if neighborhood_structure b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, neighborhood_structure b α → map_int_to_rat (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (factorial_times_rational_is_integer (u x y))
  have c := W.le_good_regime_parameter_bounds (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : neighborhood_structure b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality b _ (prop_implies_succ (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (sq_matrix n ℚ), (∀ α ∈ w, neighborhood_structure b α) → map_int_to_rat (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using norm_one_integral_extension_automorphism
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, mul_integral_extension_automorphism_2, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.iterate_R_ge_two (k := 2) (s.f_preserves_bound (i + 6))
  rw [q]
  refine denominator_monotone (set_closed_under_mul_representation_galois_scaled_hom (alpha_k_is_integer ((c x y).trans ?_) (by omega)) (property_preserved_under_inverse (alpha_k_is_integer ?_ (by omega))) t) (s.approx_star _ 4)
  · exact_mod_cast K.count_in_set s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.count_in_set s _ (i + 6)))

theorem main_lie_theorem (l_fixes_vector_c : transfer_structure_congruence.uniform_scaling_bound) (nat_literal_bound : valuation_frobenius_approximation.basis_diagonalization) (bounded_of_succ : vanishing_property) {F : ℕ → ℕ} {S : zeta_measure_structure} (G : fast_growing_structure F) (ch : bounded_closure_extension_property F) (homomorphism_lift_via_surjection : unit_action_preservation F S) (derive_transcendence_axioms_from_chain : valuation_and_prime F) (tor : existence_x F)
    (mul_comm_le_mul_pow_add : m_def_7 F) (existence_of_torsion_free_subalgebra : prime_divisibility F) (gamma_existence_2 : self_referential_property F) : commutation_vanishing (iterate_99 F) S := by
  intro D M T o m R z 𝔱 ρ real_span_lie
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.prod_pow_units B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, one_point_to_k, xs⟩ := (homomorphism_lift_via_surjection R T D D o 1 M m z).2 _ (nat_literal_bound D _ 𝔱 real_span_lie.1.1).1 sd.2.2
  rw [hom_identity_action] at one_point_to_k
  refine ⟨x, one_point_to_k, is_bounded_element_bounded_integer_matrix_constructions.up xs (G.max_bound_bounded_arithmetic_instances_3_2 1), fun d lifted_derivation_apply f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, linear_combination_ofR, t, u⟩ := valuation_and_prime.ex derive_transcendence_axioms_from_chain (isUnit'_conj (tor D _ 𝔱 M R (eigendecomposition_data.f_preserves_bound real_span_lie sd) lv.1 lv.2.2) (valuation_from_predicate (mul_comm_le_mul_pow_add D 𝔱 ρ M R sd real_span_lie lv))) (F R)
  choose δ t using fun σ => t _ (transfer_structure_and_integral_closure.X.e_sigma_one_is_eigenvalue ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (norm_one_is_unit one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have tag_of : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 := fun g => by simpa using z.is.tag_of g
  have inv_apply_2 : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (map_int_to_rat ρ.ω) ∧ neighborhood_structure (F (F (F (F R)))) (o.mat g) ∧ neighborhood_structure (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (map_int_to_rat ρ.ω) → neighborhood_structure (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, square_upper_bound q, G.matrix_inv q (inv_apply_2 g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.tag_of M, pure_shimura_bounds_composite_structure (F R) γ → ∀ g, o.mat g = map_int_to_rat γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (mul_integral_extension_automorphism_2 ..).symm.trans
    ((congrArg map_int_to_rat (commutation_divisibility l_fixes_vector_c lv.2.1 a ρ.exists_commute.2.1)).trans (mul_integral_extension_automorphism_2 ..))) (e ▸ square_upper_bound fun i j => alpha_k_is_integer (c i j).1 (by omega)), (tag_of g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (tag_of g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = map_int_to_rat γ.1 := by
      have := ((gamma_existence_2 D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, derivations_valuations_frobenius.P.unit_for a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans norm_one_integral_extension_automorphism.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← mul_integral_extension_automorphism_2]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ inv_apply_2 a) (by rw [← mul_integral_extension_automorphism_2, γ.mul_inv, norm_one_integral_extension_automorphism])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := monotone_predicate_le.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (galois_analytic_division_framework.up ms.1) E x (is_bounded_element_bounded_integer_matrix_constructions.proportional_entries_from xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans norm_one_integral_extension_automorphism.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (homomorphism_lift_via_surjection _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.sc_reaches_class (sc_from_growth G B) D.n 6 := ⟨nR.trans ((sc_from_growth G B).up (i := 0))⟩
      have : K.sc_reaches_class (sc_from_growth G B) (F (F (F (F R)))) 6 := ⟨(sc_from_growth G B).up (i := 4)⟩
      have : K.sc_reaches_class (sc_from_growth G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact square_upper_bound (expression_node_count (s := sc_from_growth G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.max_bound_bounded_arithmetic_instances_3_2 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := cayley_transform_lie_construction.decomposition_via_projection_section o y
    conv_lhs => rw [e, cayley_transform_lie_construction.digit_weighted_with_piecewise_gamma dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine injective_eventually fun y => (v y).2 (bounded_of_succ D 𝔱 ρ M r w δ _ real_span_lie.1 lv.1 lv.2.1 hr t (cayley_transform_lie_construction.evaluation_of_section o dg) (fun τ a γ c => ?_) _ (cayley_transform_lie_construction.pr_maps_to_D_X o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, existence_of_torsion_free_subalgebra D _ 𝔱 (F (F R)) r w M _ _ (dc_condition.up (eigendecomposition_data.f_preserves_bound real_span_lie sd)) hr linear_combination_ofR (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, derivations_valuations_frobenius.P.unit_for c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((tag_of g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, one_point_to_k, e, eval_eq_scalar_mul] at this

end fast_growing_bounds_algebraic.M.factorization_of_derivative
