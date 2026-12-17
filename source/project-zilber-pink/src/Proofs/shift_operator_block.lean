import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity
import Proofs.axiom_conjunction_holds

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple)

namespace lift_elimination_step

theorem linear_independence_block_matrix_extension {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have boolean_component_weight : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM boolean_component_weight) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def block_matrix_construction_shift_operator_and_block_matrix_bounds (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then four_point_cayley_matrix w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem shift_bilinear_expansion (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    four_point_cayley_matrix u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * four_point_cayley_matrix u α (k β) := by
  simp only [four_point_cayley_matrix, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem shift_orthogonality_condition [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, four_point_cayley_matrix w α (k β) = 0) (i : ι) :
    compatible_weight_transfer (shift k i) (Sum.elim w w') fun α => block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, four_point_cayley_matrix (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [shift_bilinear_expansion]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [four_point_cayley_matrix, Fintype.sum_sum_type, block_matrix_construction_shift_operator_and_block_matrix_bounds]
    · rw [shift_bilinear_expansion]
      simp [four_point_cayley_matrix, Fintype.sum_sum_type, Fintype.sum_prod_type, block_matrix_construction_shift_operator_and_block_matrix_bounds, mul_comm]

theorem unit_determinant_preserves_property {A : masking_structure} (P : A.e7_structure) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (k : σ' → 𝒜 → ℤ) (hw : cone_relation P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β')).det)) :
    cone_relation P (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := ι) w w' k) := by
  set f : A.main_hypotheses_bundle_automorphic_transfer_framework_2 →+* probabilistic_independence_bounds.positive_valuation_set P.1 := WittVector.constantCoeff.comp P.2 with hf
  have differentiability_of_matrix_determinant : (Matrix.of fun β β' => f (four_point_cayley_matrix w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β')) =
        Matrix.of fun β β' => f (four_point_cayley_matrix w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linear_independence_block_matrix_extension (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw differentiability_of_matrix_determinant
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [block_matrix_construction_shift_operator_and_block_matrix_bounds]
  · simp only [Matrix.of_apply, block_matrix_construction_shift_operator_and_block_matrix_bounds, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def index_select_nonneg (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def scale_left_component (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem sum_of_selected_squared_bound {A : masking_structure} (S : algebraic_cocycle_data A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : quadratic_form_bound_sieve_bilinear_intersection_axioms) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    h_mu_property S (∑ i : Fin N, index_select_nonneg a i) (scale_left_component (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.kappa_nonneg))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, index_select_nonneg a i) (.inl α, j) : ℝ) -
      scale_left_component (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, index_select_nonneg, scale_left_component]
  have h2 : ∀ i β j, |((∑ i' : Fin N, index_select_nonneg a i') (.inr (i, β), j) : ℝ) -
      scale_left_component (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, index_select_nonneg, scale_left_component]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem coprime_inl_component [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    compatible_weight_transfer (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [four_point_cayley_matrix, Fintype.sum_sum_type, block_matrix_construction_shift_operator_and_block_matrix_bounds]⟩

theorem monotonicity_of_relation (encoding_monotone_in_cost_proof : bounded_height_framework.E.encoding_monotone_in_cost) {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n} {P : A.e7_structure}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → integer_valued_function} {w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.ratfunc_eval_and_deriv_pair P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.ratfunc_eval_and_deriv_pair P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (encoding_monotone_in_cost_proof _ _ _ _ _ hE hp)).trans he⟩

theorem theta_ratio_finset {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) :
    100 ≤ L.ε ∧ L.S.entropy_bound_m ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.sieve_constant ≤ L.μ₁ := by
  obtain ⟨⟨hU, quadratic_form_real_part_nonnegativity, nonnegativity_bound⟩, ⟨is_homogeneous_2, -, h_comp_cond⟩, -, h_extra_2, ⟨h_sieve_inequality, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have beta_representation_prop : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have upper_sub : (0 : ℝ) < L.U := by linarith
  have base_u_squared : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast nonnegativity_bound
  have lam_fst_eq_sum_smul : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans is_homogeneous_2
  have transcendence_degree_extension_finiteness : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos upper_sub 5]
  have eisenstein_lambert_series : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.f_prime_additive.nonneg
  have h_one_le_5 : (1 : ℝ) ≤ L.S.cubic_rational_function_identity := by exact_mod_cast L.S.one_le
  have transcendence_basis_valuation_finiteness := pow_pos upper_sub 5
  have submonoid_of_integrality := pow_pos upper_sub 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε, le_div_iff₀ transcendence_basis_valuation_finiteness]
    linarith
  · have filter_eval_clear_denominator : L.S.entropy_bound_m * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.entropy_bound_m ≤ 2 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) := by
        rw [algebraic_cocycle_data.entropy_bound_m]
        have : (L.S.cubic_rational_function_identity : ℝ) ^ 2 ≤ (L.S.cubic_rational_function_identity : ℝ) ^ 3 := pow_le_pow_right₀ h_one_le_5 (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have lam_upper_bound : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lam_fst_eq_sum_smul
      have g_inverse_lipschitz : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have eventually_property_c_at_top : 0 ≤ L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3 := by positivity
      have bounded_height_and_index_main_implication : 0 ≤ L.S.entropy_bound_m := by rw [algebraic_cocycle_data.entropy_bound_m]; positivity
      calc L.S.entropy_bound_m * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 submonoid_of_integrality.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.cubic_rational_function_identity : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right g_inverse_lipschitz eisenstein_lambert_series
    rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h, le_div_iff₀ submonoid_of_integrality]
    exact filter_eval_clear_denominator
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.top, auxiliary_structure_sieve_bilinear_intersection_axioms.h]
    field_simp
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.h]
    positivity
  · rw [auxiliary_structure_sieve_bilinear_intersection_axioms.ε]
    field_simp
  · nlinarith
  · have computable_height_bound_2 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have h_factorial_disc := pow_pos upper_sub 14
    have s_unit_equation_bound := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right computable_height_bound_2 s_unit_equation_bound).trans hJ2
    rcases le_or_gt L.S.sieve_constant 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos h_factorial_disc.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.sieve_constant) ≤ (L.U : ℝ) ^ 15 * L.S.sieve_constant := by
        rw [e]
        nlinarith [mul_pos h_factorial_disc h]
      nlinarith

theorem exponential_decay_bound_shift_operator_and_block_matrix_bounds {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, h_root_subfield, hN, -⟩, -⟩ := hL
  have beta_representation_prop : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have height_bound_implications : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have computable_height_bound_2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have transcendence_basis_valuation_finiteness : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have h_pow_ineq_8 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.linear_poly_t - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.linear_poly_t - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.linear_poly_t - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h_root_subfield])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem existence_of_shifted_approximation {A : masking_structure} {n : ℕ} {L : auxiliary_structure_sieve_bilinear_intersection_axioms A n} (hL : L.lifting_hypotheses) (mid_bound : carry_property)
    (approximation_polynomial_compatibility_encoding_approximation_entropy : bounded_height_framework.E.approximation_polynomial_compatibility_approximation_framework) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → integer_valued_function) (V : Fin N × σ' → integer_valued_function)
    (h_trans_basis : realizes_L (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have h_card_exp_bound : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, approximation_polynomial_compatibility_encoding_approximation_entropy _ _ _ hg fun l v => v (.inl l)⟩)
    ((mid_bound (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_trans_basis).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v boolean_component_weight α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := boolean_component_weight _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have g_inverse_lipschitz : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, g_inverse_lipschitz]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right h_card_exp_bound (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem representation_update_under_unit_determinant (h_approx_update : embedding_exists) (bilinear_axioms : approximation_data_implies_structure_sieve_bilinear_intersection_axioms_3) {A : masking_structure} {n : ℕ} {S : algebraic_cocycle_data A n}
    {P : A.e7_structure} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → integer_valued_function} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ l, probabilistic_independence_bounds.Loc (Z l))
    (V : Fin N × σ' → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (k : σ' → 𝒜 → ℤ)
    (existence_of_differentiable_determinant_function : ∀ α β, four_point_cayley_matrix w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : exists_renaming_subgroup) (hrep : S.ratfunc_eval_and_deriv_pair P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => four_point_cayley_matrix w' β (k β')).det))
    (hoff : bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple (shift k i) (Sum.elim Z V)) p') :
    S.ratfunc_eval_and_deriv_pair P (Sum.elim Z V) (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (index_select_nonneg a i) (g • y) e (p - p') := by
  classical
  have hfr : cone_relation P (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k) := unit_determinant_preserves_property P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (bilinear_axioms S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' one_point_weighted_sum_probabilistic_independence_bounds hoff (shift_orthogonality_condition w w' k existence_of_differentiable_determinant_function i)
  have hs := ((h_approx_update S P (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (index_select_nonneg a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [index_select_nonneg]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [index_select_nonneg, this]

theorem representation_restriction_to_inl (h_approx_update : embedding_exists) (encoding_monotone_in_cost_proof : bounded_height_framework.E.encoding_monotone_in_cost) {A : masking_structure} {n : ℕ}
    {S : algebraic_cocycle_data A n} {P : A.e7_structure} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (w' : σ' → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.ratfunc_eval_and_deriv_pair P Z (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (∑ i : Fin N, index_select_nonneg a i) x e p)
    (hgd : h_mu_property S (∑ i : Fin N, index_select_nonneg a i) (scale_left_component (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.ratfunc_eval_and_deriv_pair P Z (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have h_k_exists_3 := encoding_monotone_in_cost_proof _ _ _ _ _ hE hp
  have f_prime_additive := h_approx_update S P (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (scale_left_component (N : ℝ≥0) a) P E :=
    (f_prime_additive.sub (τ := σ) Sum.inl (scale_left_component (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [scale_left_component]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.field_map P x) (S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (scale_left_component (N : ℝ≥0) a) P E)
        ≤ dist (A.field_map P x) (S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (∑ i, index_select_nonneg a i) P E) +
          dist (S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (∑ i, index_select_nonneg a i) P E)
            (S.scaled_y0 (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (scale_left_component (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E h_k_exists_3) (by rw [(f_prime_additive.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end lift_elimination_step

open lift_elimination_step in
theorem implication_chain_main_result_main_estimates_and_descent_3 : implication_chain_to_sieve_bilinear_intersection_axioms_10 := by
  intro h_intro_116 h_weight_bound_8 h_approx_update bilinear_axioms mid_bound h_intro_16 evaluate_at_onepoint A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c intro_hypothesis hσ'
    existence_of_differentiable_determinant_function differentiability_of_matrix_determinant det_blocks_11 hk h_inj_result Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨y, h_y_exists_5, h_exists_y_2⟩ := h_inj_result Z one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨-, -, -, -, approximation_polynomial_compatibility_encoding_approximation_entropy, -, -, approx_poly_compat, approximation_sum_combination_encoding_approximation_entropy, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, encoding_monotone_in_cost_proof, -, h_axiom, -, -⟩ := bounded_height_framework.E.all_axioms_conjunction_holds
  obtain ⟨hε, filter_eval_clear_denominator, htop, hh, h_structural_bound, hκ, hμ⟩ := theta_ratio_finset hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.U_at_least_100.1
  have pred_trace : L.S.transpose_2 ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have valuation_bound_submodule_2 : 0 < N := hN ▸ pow_pos (by have := hL.U_at_least_100.1; omega) _
  have h_reduction_bound : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose ideal_of_variety ideal_choice using one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_depends_on_7 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion ideal_of_variety : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := fun l =>
    (ideal_choice l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem ideal_of_variety (Finset.mem_univ l)))
  obtain ⟨V, I', h_param, hV⟩ := approx_poly_compat (τ := Fin N × σ') (Finset.univ.biUnion ideal_of_variety) fun _ => L.x
  have h_trans_basis : realizes_L (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := approximation_sum_combination_encoding_approximation_entropy Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV h_param (fun _ _ _ _ => rfl) h_depends_on_7 one_point_weighted_sum_probabilistic_independence_bounds
      (fun _ => le_rfl) (probabilistic_independence_bounds.independent_family_measure.probability_of_false_event fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → integer_valued_function) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact h_axiom _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add intro_hypothesis.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨decay_bound, h_lift_injective⟩ := exponential_decay_bound_shift_operator_and_block_matrix_bounds hL hcard
  have weighted_monomial_function := (mid_bound (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x h_trans_basis).1 L.S
    (by rintro (l | m); exacts [intro_hypothesis.tower_one_lower_bound l, le_rfl])
  choose g hoff using existence_of_shifted_approximation hL mid_bound approximation_polynomial_compatibility_encoding_approximation_entropy z k Z V h_trans_basis hσ' hk
  have hunit := (h_intro_116 L.S).unit _ (L.J ^ 2) differentiability_of_matrix_determinant det_blocks_11
  have cone_satisfaction : L.S.weight_exception_sum_bound (c * L.μ₁ + 2 * L.J ^ 2) fun P => cone_relation P (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k) ∧
      ∀ i, L.S.ratfunc_eval_and_deriv_pair P (Sum.elim Z V) (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (index_select_nonneg a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (h_intro_116 L.S).mono ((h_intro_116 L.S).and h_exists_y_2 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨unit_determinant_preserves_property P w w' k hrep.1 hu, fun i => ?_⟩
    exact representation_update_under_unit_determinant h_approx_update bilinear_axioms hP one_point_weighted_sum_probabilistic_independence_bounds.1 V w w' k existence_of_differentiable_determinant_function a y _ _ _ i (g i) hrep hu (hoff i)
  have equivariant_module_2 : ∀ i, A.equivariant_module L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨h_y_exists_5.1.map_submodule_by_linear _, asymptotic_bounds_and_scaling.group_action_preserves_bounded h_y_exists_5.2.1 _, (A.degree_invariant_under_torsor _ h_y_exists_5.1).trans_le h_y_exists_5.2.2⟩
  have h_card_bound_31 : Fintype.card (Fin N) * L.ρ ≤ L.S.cubic_rational_function_identity := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.U_at_least_100.1; omega)
      (by norm_num))) hL.low.1
  have reduce_polynomial_identity_to_S : D + c * L.h + L.S.entropy_bound_m ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast intro_hypothesis.finsupp_of_tuple
    have threshold_bound_indexing_construction : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have u_sq_le_u_fourth : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := intro_hypothesis.ht
    rw [htop] at this ⊢
    nlinarith
  have top_nonneg : 0 ≤ L.top := by rw [htop]; positivity
  have h_sum_sieve : ∑ _i : Fin N, (D + c * L.h + L.S.entropy_bound_m) ≤ L.S.data_structure_height_bounds_and_theta_series_approximation := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h_reduction_bound]
    have pow_le_pow_right_2 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.entropy_bound_m) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left reduce_polynomial_identity_to_S (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right pow_le_pow_right_2 top_nonneg
      _ ≤ L.S.data_structure_height_bounds_and_theta_series_approximation := hL.low.2.1
  obtain ⟨x, obtain_x, index_select_result⟩ := h_intro_16 L.S (Sum.elim Z V) (block_matrix_construction_shift_operator_and_block_matrix_bounds w w' k) (index_select_nonneg a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ equivariant_module_2 h_card_bound_31 h_sum_sieve cone_satisfaction
  have hgd : h_mu_property L.S (∑ i : Fin N, index_select_nonneg a i) (scale_left_component (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := sum_of_selected_squared_bound L.S h_weight_bound_8 N a L.U (by exact_mod_cast intro_hypothesis.sum)
    have h0 : 0 ≤ h_mu_property L.S (∑ i : Fin N, index_select_nonneg a i) (scale_left_component (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [h_reduction_bound, mul_div_assoc', h_structural_bound]
        ring
      rw [e, h_reduction_bound]
      have bounded_height_finite_cover : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have beta_representation_prop : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ bounded_height_finite_cover, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast valuation_bound_submodule_2)
      (show 0 < L.ε / 5 by linarith)]
  have h_sieve_weight_2 : L.S.multiplicative_homomorphism_structure (Sum.elim Z V) (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.transpose_2 + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.sieve_constant) := by
    refine (h_intro_116 L.S).mono index_select_result (by simp) fun P hP hrep => ?_
    have h := representation_restriction_to_inl h_approx_update encoding_monotone_in_cost_proof hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [h_lift_injective, hL.normalized_squared_norm.1])
    refine monotonicity_of_relation encoding_monotone_in_cost_proof h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.entropy_bound_m) := obtain_x.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have h_exp_bound_21 : L.S.compatible_family_truncated_gauge_approximation (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := weighted_monomial_function P hP
    exact ⟨E, encoding_monotone_in_cost_proof _ _ _ _ _ hE decay_bound⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := intro_hypothesis.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', h_eval_witness, h_eval_one⟩ := evaluate_at_onepoint L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (block_matrix_construction_shift_operator_and_block_matrix_bounds (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.transpose_2 + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.sieve_constant) (by exact_mod_cast valuation_bound_submodule_2) obtain_x.1 hD h_sieve_weight_2 h_exp_bound_21 h_trans_basis.1
    ((probabilistic_independence_bounds.independent_family_measure.probability_of_false_event fun ω ⟨α, h⟩ => h rfl).le.trans hL.normalized_squared_norm.1.le)
    (coprime_inl_component w w' k) intro_hypothesis.card hsum
  have h_sum_bound_4 : c * L.ε + L.S.transpose_2 + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.sieve_constant ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [h_reduction_bound]
    push_cast
    linarith
  exact ⟨y', h_eval_witness, (h_intro_116 L.S).mono h_eval_one hm fun P _ h => monotonicity_of_relation encoding_monotone_in_cost_proof h h_sum_bound_4 le_rfl⟩

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
