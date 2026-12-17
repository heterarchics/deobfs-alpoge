import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.lattice_norm_geometry
import Proofs.eigenvalue_quotient_action
import Proofs.theta_lattice_bounds

set_option linter.unusedSectionVars false
open Module Matrix ring_automorphism_lifting.K vanishing_ideal_cone_geometry galois_stabilizer_arithmetic
noncomputable section
namespace lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ)}

theorem monomial_map_structure.one_2 : monomial_map_structure (1 : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem monomial_map_structure.mul (h : monomial_map_structure M) (h' : monomial_map_structure M') : monomial_map_structure (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem monomial_map_structure.norm (z : r ≠ 0) (h : monomial_map_structure M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem monomial_map_structure.conditional_select (h : monomial_map_structure M) {y} (k : bounded_matrix_structure (M y · ≠ 0)) : bounded_matrix_structure (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem unitary_finite_bound (z : r ≠ 0) : {M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) | monomial_map_structure M}.Finite ∧
    {M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) | monomial_map_structure M}.ncard ≤ (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r × Fin (2 * r ^ 2)) → End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) | monomial_map_structure M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem monomial_map_structure.inv_2 (z : r ≠ 0) (h : monomial_map_structure M) : ∃ M', monomial_map_structure M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, monomial_map_structure (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ monomial_map_structure.one_2
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (unitary_finite_bound z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem lattice_congruence_injectivity (z : r ≠ 0) {b b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r} (h : project_to_tail b' - project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_pair.1 h
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem lattice_scaling_in_sublattice (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r) (z : r ≠ 0) : r • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
  have poly_f : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine mem_lattice_iff_pair.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [pair_to_lattice_element, project_to_tail] <;> field_simp

theorem root_of_unity_power_analytic_bounds_quadratic_forms (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) : ex q ^ (2 * m) = 1 := by
  rw [← complex_exp_two_mul_integer k, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem unitary_transfer_theorem (d : 2 ∣ r) (z : r ≠ 0) (T : pair_of_rational_vectors (Fin g) → pair_of_rational_vectors (Fin g)) (φ : pair_of_rational_vectors (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ growth_condition_transcendence_degree_bounds_6 _ ↔ m • (T a' - T a) ∈ growth_condition_transcendence_degree_bounds_6 _) (h₂ : 2 • T 0 ∈ growth_condition_transcendence_degree_bounds_6 _)
    (h₃ : ∀ a, r • a ∈ growth_condition_transcendence_degree_bounds_6 _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ (Ω' : _) (c : ℂ), symmetric_positive_definite_imaginary Ω' ∧ c ≠ 0 ∧ ∀ a, relation_data_fast_growing_bounds_algebraic Ω' (replace_form a) = c * ex (φ a) * relation_data_fast_growing_bounds_algebraic Ω (replace_form (T a))) :
    ∃ M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ), monomial_map_structure M ∧ ∀ Ω Ω' (c : ℂ), symmetric_positive_definite_imaginary Ω →
      (∀ a, relation_data_fast_growing_bounds_algebraic Ω' (replace_form a) = c * ex (φ a) * relation_data_fast_growing_bounds_algebraic Ω (replace_form (T a))) → fin_function_fin_equiv_combinatorics r Ω' = c • M (fin_function_fin_equiv_combinatorics r Ω) := by
  have t : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r, r • T (project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := fun b => by
    have e1 := (h₁ 0 (project_to_tail b) r).1 (by rw [sub_zero]; exact lattice_scaling_in_sublattice b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ growth_condition_transcendence_degree_bounds_6 (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => decomposition_of_scalar_multiple z (t b)
  have k : ∀ b b' (m : ℕ), m • (project_to_tail b' - project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 _ ↔ m • (project_to_tail (π b') - project_to_tail (π b)) ∈ growth_condition_transcendence_degree_bounds_6 _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (mem_lattice_iff_pair.2 ⟨_, rfl⟩) (mem_lattice_iff_pair.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => lattice_congruence_injectivity z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℚ := fun b =>
    φ (project_to_tail b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - cross_term_matrix (pair_to_lattice_element (l b)) (project_to_tail (π b)))
  let M : End ℂ (extended_index_type_sieve_bilinear_intersection_axioms (Fin g) r → ℂ) := LinearMap.pi fun b => ex (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), symmetric_positive_definite_imaginary Ω → (∀ a, relation_data_fast_growing_bounds_algebraic Ω' (replace_form a) = c * ex (φ a) * relation_data_fast_growing_bounds_algebraic Ω (replace_form (T a))) →
      fin_function_fin_equiv_combinatorics r Ω' = c • M (fin_function_fin_equiv_combinatorics r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (fin_function_fin_equiv_combinatorics r Ω) b = ex (ψ b) * fin_function_fin_equiv_combinatorics r Ω (π b) := rfl
    rw [Pi.smul_apply, this, fin_function_fin_equiv_combinatorics, fin_function_fin_equiv_combinatorics, h, hl, norm_additive_on_lattice, map_pair_preserves_structure, gaussian_shift_formula_vanishing_ideal_cone_geometry s, ← map_pair_preserves_structure, symmetric_form_preserved_under_map]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, complex_exp_add_complex_exponential_fundamentals]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => ex (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (lattice_scaling_in_sublattice b z)
    obtain ⟨v, ratio_le_sum_cross⟩ := mem_lattice_iff_pair.1 (lattice_scaling_in_sublattice (π b) z)
    have : r * cross_term_matrix (pair_to_lattice_element (l b)) (project_to_tail (π b)) = ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * cross_term_matrix (pair_to_lattice_element (l b)) (project_to_tail (π b)) = cross_term_matrix (pair_to_lattice_element (l b)) (r • project_to_tail (π b)) := by
        rw [cross_term_matrix, cross_term_matrix, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, ratio_le_sum_cross]
      simp [cross_term_matrix, pair_to_lattice_element, dotProduct]
    refine root_of_unity_power_analytic_bounds_quadratic_forms _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r * ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end lattice_reindexing_linear_maps.K.dual_basis_structure_galois_valuation_descent

end
