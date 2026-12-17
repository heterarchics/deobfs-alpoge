import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.twisted_pair_action
import Proofs.padic_unit_norm
import Proofs.padic_norm_integral_element
import Proofs.finite_aut_orbit_range
import Proofs.valuation_subring_surjective
import Proofs.hilbert_degree_inequality
import Proofs.lift_exponential_property
import Proofs.nonvanishing_component_exists
import Proofs.lattice_torsion_decomposition

set_option linter.unusedSectionVars false
open Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry generic_point_structure galois_stabilizer_arithmetic vanishing_ideal_cone_geometry.antisymmetric_bilinear_lattice Polynomial
noncomputable section
namespace lattice_reindexing_linear_maps.K.triple_absorption

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem norm_one_value_existence [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k} (h : quadratic_fourier_condition E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, dyadic_divisibility a → ∃ b, 2 • b ∈ growth_condition_transcendence_degree_bounds_6 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 4, θ (a + project_to_tail b) ≠ 0) (a : pair_of_rational_vectors n) : ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 4, ‖θ (a + project_to_tail b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : extended_index_type_sieve_bilinear_intersection_axioms n 4 => ‖θ (A + project_to_tail i)‖
  have max_valuation (A β) (m : 4 • β ∈ growth_condition_transcendence_degree_bounds_6 n) : ‖θ (A + β)‖ ≤ ‖θ (A + project_to_tail (ν A))‖ := by
    obtain ⟨i, w, e⟩ := taylor_coefficient_factorization E m
    simpa [T, u] using (congrArg norm (e θ h.left_mult_conjugation A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : extended_index_type_sieve_bilinear_intersection_axioms n 4 => smul_representative_mem four_ne_zero i
  have up {A A'} (l : A - A' ∈ growth_condition_transcendence_degree_bounds_6 n) : ‖θ (A + project_to_tail (ν A))‖ ≤ ‖θ (A' + project_to_tail (ν A'))‖ := by
    convert max_valuation A' (A - A' + project_to_tail (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := exists_nonscalar_multiple_in_lattice_algebraic_lattice_fourier_analysis a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : extended_index_type_sieve_bilinear_intersection_axioms n N => ‖θ (project_to_tail c + project_to_tail (ν (project_to_tail c)))‖
  have lo (A) (o : N • A ∈ growth_condition_transcendence_degree_bounds_6 n) : ‖θ (project_to_tail c + project_to_tail (ν (project_to_tail c)))‖ ≤ ‖θ (A + project_to_tail (ν A))‖ :=
    (integer_valued_sequences.exists_representative_decomposition z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • project_to_tail c) (smul_comm N 2 (project_to_tail c) ▸ nsmul_mem (smul_representative_mem z c) 2)
  generalize project_to_tail c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-project_to_tail (ν (2 • B))) (dyadic_divisibility.int_neg_primrec ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize project_to_tail (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ growth_condition_transcendence_degree_bounds_6 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.differentiable_division_holds ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + project_to_tail (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + project_to_tail (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := double_beta_in_set_implies_quadruple (smul_representative_mem two_ne_zero b)
      have x₃ := double_beta_in_set_implies_quadruple x₁
      have term_neg_x (γ) (o : 4 • γ ∈ growth_condition_transcendence_degree_bounds_6 n) : ‖θ (-(B + γ) + project_to_tail b)‖ ≤ ‖θ (B + project_to_tail (ν B))‖ := by
        rw [← h.left_mult_conjugation.even, show -(-(B + γ) + project_to_tail b) = B + (γ - project_to_tail b) by abel]
        exact max_valuation _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := max_valuation B (β - δ - x + project_to_tail b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := term_neg_x (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := term_neg_x δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem nonvanishing_shift_implies_property [Field k] {E : ℚ → k} {θ : pair_of_rational_vectors n → k} (h : quadratic_fourier_condition E θ) (t : (2 : k) ≠ 0) (s : multiplicative_submultiplicative θ)
    (ne : ∀ a, ∃ b : extended_index_type_sieve_bilinear_intersection_axioms n 4, θ (a + project_to_tail b) ≠ 0) : theta_non_degenerate 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (project_to_tail i) ⟨2, smul_representative_mem four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := exists_correction_nonvanishing h t ![-a + project_to_tail i, -a + project_to_tail i, project_to_tail i + x, -(project_to_tail i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.left_mult_conjugation.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end lattice_reindexing_linear_maps.K.triple_absorption

end
