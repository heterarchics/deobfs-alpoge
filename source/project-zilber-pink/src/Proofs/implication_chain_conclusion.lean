import Mathlib
import Proofs.valuation_ring_lift

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation
open Matrix MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius
open matrix_degree_bounded (transcendental_witness multiplier_structure Eqv bounded_prime_predicate toroidal_decomposition_data good_submodule_condition growth_param_conditions map_int_to_rat le_pow_base_bound transpose_2 tower_10_pow_100 admissible_moduli has_good_index matrix_inverse_data multiplicative_submultiplicative shift_le_out submodule_extension_structure ramification_controlled_set chain_and_tails_property mellin_transform_zeta nonvanishing_existence valuation_uniqueness_implies_alpha_existence span_condition_with_coprimality_and_red)

theorem conj_and_of {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : holds_for_all_large_primes_def P) (hQ : holds_for_all_large_primes_def Q) :
    holds_for_all_large_primes_def fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem implies_valuation_frobenius_approximation {P Q : ∀ p, transcendental_witness p → Prop} (hP : contraction_like_map P) (h : ∀ p v, P p v → Q p v) : contraction_like_map Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem and_of_valuation_frobenius_approximation_2 {P Q : ∀ p, transcendental_witness p → Prop} (hP : contraction_like_map P) (hQ : contraction_like_map Q) : contraction_like_map fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := conj_and_of hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem antitone_valuation_frobenius_approximation {K K' : filtration_structure_filtration_weight_decomposition} (hle : K ≤ K') {V : ValuationSubring ℂ} {p : ℕ} (h : weight_data_structure_analytic_structural_axioms K' V p) : weight_data_structure_analytic_structural_axioms K V p :=
  fun a ha => h a (hle ha)

theorem and_of_valuation_frobenius_approximation_3 {P Q : ∀ p, transcendental_witness p → Prop} (hP : group_action_analytic_solution P) (hQ : group_action_analytic_solution Q) : group_action_analytic_solution fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, implies_valuation_frobenius_approximation (and_of_valuation_frobenius_approximation_2 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact antitone_valuation_frobenius_approximation le_sup_left hs
  · exact antitone_valuation_frobenius_approximation le_sup_right hs

theorem combine_x {P Q R : ∀ p, transcendental_witness p → Prop} (hP : group_action_analytic_solution P) (hQ : contraction_like_map Q) (h : ∀ p v, P p v → Q p v → R p v) : group_action_analytic_solution R := by
  obtain ⟨K, hK, hP⟩ := hP
  exact ⟨K, hK, implies_valuation_frobenius_approximation (and_of_valuation_frobenius_approximation_2 hP hQ) fun p v h' hs => h p v (h'.1 hs) h'.2⟩

theorem main_implication_chain_conclusion_valuation_frobenius_approximation : main_implication_chain_3_valuation_frobenius_approximation := by
  intro h_intro_60 h_intro_70 hRA h_assumption_4 h_intro_117 h_m_def h_assumption_3 hr_applied h_solution_mod h_41 h_intro_9 obtain_result_7
  intro S hS D c 𝔱 M T o m h_growth_conditions_2 hM h3 hIs
  have combined_height : strong_valuation_condition (S.C D) c 𝔱 := h_intro_9 D (S.C D) c 𝔱 ⟨S⟩ h_growth_conditions_2
  obtain ⟨r, -, hr, hrM, h_aeval_nonzero⟩ := h_assumption_3.2 _ (obtain_result_7 S hS D c 𝔱 M T o m h_growth_conditions_2 hM h3 hIs) M hM
  have combined_height_2 := h_intro_117 D (S.C D) M T o m hM h3 hIs c 𝔱 r h_growth_conditions_2 combined_height hr hrM h_aeval_nonzero
  have h_span_insert := (hr_applied D c 𝔱 h_growth_conditions_2).1
  obtain ⟨x, hxc, hxQ⟩ := (h_m_def D (S.C D) M T o m hM h3 hIs).1 c h_span_insert
  have h_bound_61 : contraction_like_map fun p v => m.triplet_structure v.V x := by
    obtain ⟨N, hN, h⟩ := (h_intro_60 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have h_second_component_18 := h_assumption_4 D c 𝔱 3 h_growth_conditions_2 (by norm_num)
  have h_divisibility_3 := (h_solution_mod D c 𝔱 h_growth_conditions_2).1
  have hG := (h_m_def D (S.C D) M T o m hM h3 hIs).2
  have hL := h_41 D (S.C D) M T o m hM h3 hIs
  have pade_approx_main := hL.2.2 c 𝔱 h_growth_conditions_2
  refine combine_x (and_of_valuation_frobenius_approximation_3 combined_height_2 h_second_component_18)
    (and_of_valuation_frobenius_approximation_2 hG (and_of_valuation_frobenius_approximation_2 hL.2.1 (and_of_valuation_frobenius_approximation_2 pade_approx_main h_bound_61))) ?_
  rintro p v ⟨hb, ht⟩ ⟨hgd, linear_le_tower, h_witness_50, existence_special_eigenvector⟩ N j A hN hA
  obtain ⟨δ', h_delta_prime_bound⟩ := ht _ h_divisibility_3
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_delta_prime_bound.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_intro_70 T m v.V p hgd.1 x).1 existence_special_eigenvector
  obtain ⟨s, Φ, log_height_bound_10, -⟩ := hb δ x I τ h_delta_prime_bound hxc hxQ hτ
  obtain ⟨A', hA', h_fderiv_dot, -⟩ := linear_le_tower N j hN
  have exp_cancel : A = A' := Subgroup.ext fun g => (hA g).trans (hA' g).symm
  subst exp_cancel
  exact hRA T m v.V p hgd.1 s δ Φ x I τ A log_height_bound_10 h_fderiv_dot (h_witness_50 N j A δ hN hA h_delta_prime_bound)

end almost_complex_lattice_automorphic.valuation_frobenius_approximation
