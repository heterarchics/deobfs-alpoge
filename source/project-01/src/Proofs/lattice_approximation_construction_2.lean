import Proofs.lattice_approx_construction

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.lattice_approximation_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation normed_smul_metric_space

def indep_loc_exists_transform : Prop := ∀ {Γ Δ Θ : Type} {T : product_finite_type → Γ} {Z : product_finite_type → Δ} {E : product_finite_type → Θ}, Indep T Z → Loc E →
  ∃ g : equiv_relabeling_as_monodromy_matrix, loc_rename g T = T ∧ Indep (computable_pair_computable_function_closure_5_2 (loc_rename g E) T) Z

def ball_measurable : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {witness_structure_algebraic_independence_closure : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {lam η e : ℝ} {Γ Δ : Type}
  (S : dense_embedding_data witness_structure_algebraic_independence_closure n lam η) {Z : product_finite_type → Γ} {T : product_finite_type → Δ} {y : S.W.M.F} {r : witness_structure_algebraic_independence_closure.M.F}, Loc Z → Loc T → stabilizer_of_fixed_point T y →
  (∀ g : equiv_relabeling_as_monodromy_matrix, loc_rename g Z = Z → dist r (S.map_2 (g • y)) ≤ e) → dist r (S.map_2 (proj_onto_config_range Z y)) ≤ e

def equivalence_locality_composition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
  [AddCommGroup Γ] {x y : (product_finite_type → Γ) → W.M.F} {Z : product_finite_type → Δ} {f : Δ → Γ} {z : W.M.F} {a b : ℝ}, Eqv x → eqv_and_measurable_structure y → stabilizer_of_fixed_point Z z →
  pairwise_approximate_independence a x y → approximate_independence_bound b y Z f z → approximate_independence_bound (2 * a + 2 * b) x Z f z

def split_component_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l), parameter_constraints_germ_weight_and_complexity_bounds p n l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l → j < n →
  1 ≤ ρ → splitting_condition_structure l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t (lift_one_plus (L.G j)) (L.G j) (L.q j) ∧
    eqv_and_measurable_structure (closed_under W l fun E => ρ • L.q j E) ∧ Le (closed_under W l fun E => ρ • L.q j E) fun E => l • L.G (j + 1) E

def sobolev_fourier_coefficient_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {l ρ : ℝ≥0}
  {t J η η' : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η' l), parameter_constraints_germ_weight_and_complexity_bounds p n l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l →
  probabilistic_independence_bounds.sieve_parameter_conditions p η' l → 1 ≤ ρ → η = η' + 2 / ρ → j < n →
  ∃ q, splitting_condition_structure l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t (L.G (j + 1)) (L.G j) q ∧ Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E

def equivariant_lift_commutes : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} (θ : ℝ≥0)
  {y : reduction_structure_residue_map_module_structure W (j + 1)} {y' : reduction_structure_residue_map_module_structure W j}, 7 ≤ p → Eqv y → Eqv y' → ∃ y₄, equivalence_via_theta_combination θ y y' y₄

def lifted_expression_distance_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t d π : ℝ}
  {x y q y₄ : reduction_structure_residue_map_module_structure W (j + 1)} {x' y' : reduction_structure_residue_map_module_structure W j}, 7 ≤ p → splitting_condition_structure l θ R t x x' q → Eqv y → Eqv y' → equivalence_via_theta_combination θ y y' y₄ →
  0 ≤ t → (∀ E E₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E E₂) → hermitian_norm (proj_onto_special_set (theta_weighted_combination θ y y' E E₂)) ≤ π) →
  (pairwise_approximate_independence d (fun E => l • x E) y → pairwise_approximate_independence d (fun E => l • x' E) y' → pairwise_approximate_independence (6 * d + 2 * √(20 * l * t * π)) q y₄) ∧
  (pairwise_approximate_independence d y (fun E => l • x E) → pairwise_approximate_independence d y' (fun E => l • x' E) → pairwise_approximate_independence (6 * d + 2 * √(20 * l * t * π)) y₄ q)

def dist_squared_norm_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {d η η' ν : ℝ}
  {D : dense_data_structure W} (L : step_finite_decomposition D η l) (L' : step_finite_decomposition D η' l) {y : reduction_structure_residue_map_module_structure W j}, probabilistic_independence_bounds.sieve_parameter_conditions p η l → probabilistic_independence_bounds.sieve_parameter_conditions p η' l →
  j * eval_option_pl_u η ≤ 1 → j * eval_option_pl_u η' ≤ 1 → Eqv y → pairwise_approximate_independence d (fun E => l • L'.G j E) y → (pairwise_approximate_independence d y fun E => l • L.G j E) →
  (∀ E, proper_analytic_action_data E → hermitian_norm (proj_onto_special_set (y E)) ≤ ν) → ∀ E, proper_analytic_action_data E →
  dist (y E) (l • L'.G j E) ^ 2 ≤ l ^ 2 * (j * (eval_option_pl_u η - eval_option_pl_u η')) + (d + ν) * (4 * l + (d + ν))

def pre_composition_identity_lattice_approximation_construction_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x x' : reduction_structure_residue_map_module_structure W j},
  eqv_and_measurable_structure x → (Le x fun E => c • algebraic_zeros_property W E) → eqv_and_measurable_structure x' → ∀ A₁ A₂, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 A₁ A₂) → ∀ s : ℤ,
  pre c x (linear_form_shift A₁ A₂ s) ⊞₂ pre c x' A₂ =
    c • algebraic_zeros_property W (computable_pair_computable_function_closure_5_2 (zmod_digit_extraction p 0 ∘ A₁) (zmod_digit_extraction p 0 ∘ A₂)) ⊞₂ (x (linear_form_shift (zmod_divide_by_p p j ∘ A₁) (zmod_divide_by_p p j ∘ A₂) s) ⊞₂ x' (zmod_divide_by_p p j ∘ A₂))

def pre_image_preserves_properties : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {c : ℝ≥0} {x : reduction_structure_residue_map_module_structure W j},
  eqv_and_measurable_structure x → (Le x fun E => c • algebraic_zeros_property W E) →
  eqv_and_measurable_structure (pre c x) ∧ Le (pre c x) (fun E => c • algebraic_zeros_property W E) ∧ ∀ x', eqv_and_measurable_structure x' → Le x x' → Le (pre c x) (pre c x')

def approximation_pre_image_transfer : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {l θ R : ℝ≥0} {t : ℝ}
  {x q : reduction_structure_residue_map_module_structure W (j + 1)} {x' : reduction_structure_residue_map_module_structure W j}, 7 ≤ p → θ + R = 3 * l → splitting_condition_structure l θ R t x x' q →
  splitting_condition_structure l θ R t (lift_one_plus x) (lift_one_plus x') (pre R q)

def scaling_commutes_with_projection_lattice_approximation_construction_3 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {l R ρ : ℝ≥0} {q : reduction_structure_residue_map_module_structure W j},
  l ≤ ρ * R → eqv_and_measurable_structure q → ∀ E, proper_analytic_action_data E → closed_under W l (fun E => ρ • pre R q E) E = pre l (closed_under W l fun E => ρ • q E) E

def ladder_top_level_identity : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j : ℕ} {l : ℝ≥0} {η : ℝ}
  {D : dense_data_structure W} (L : step_finite_decomposition D η l) (E : product_finite_type → ZMod (p ^ j)), proper_analytic_action_data E → digit_value L j j E = algebraic_zeros_property W E

def intermediate_level_approximation : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n i j : ℕ} {l ρ : ℝ≥0}
  {t J η : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l), parameter_constraints_germ_weight_and_complexity_bounds p n l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l → 1 ≤ ρ →
  i ≤ j → j < n → ∃ q, splitting_condition_structure l (epsilon_bound_probabilistic_independence_bounds η l) (epsilon_bound_v2 η l) t (digit_value L (i + 1) (j + 1)) (digit_value L i j) q ∧
    eqv_and_measurable_structure (closed_under W l fun E => ρ • q E) ∧ Le (closed_under W l fun E => ρ • q E) fun E => l • digit_value L i (j + 1) E

def equivariant_height_invariance : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {j Q : ℕ} [NeZero Q] {Δ : Type}
  (l : ℝ≥0) {J m : ℝ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F}, local_data_structure_lattice_approximation_construction Z x a j m J → ∃ Y : reduction_structure_residue_map_module_structure W j, is_equivariant_with_constraint Z x a l Y

def distance_bound_close_functions : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : reduction_structure_residue_map_module_structure W j}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → j ≤ n →
  local_data_structure_lattice_approximation_construction Z x a j m J → is_equivariant_with_constraint Z x a l Y → equivariant_projection Z x a j m J d → ∀ V : product_finite_type → ℤ, Indep V Z → (∀ ω, 2 * |(V ω : ℝ)| ≤ m) →
  ∀ E, proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ V ω) ≤ J⁻¹ ^ 4 → dist (construct_equivariant_map Z x a l V) (Y E) ≤ d + 1

def approximation_covering_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y : reduction_structure_residue_map_module_structure W j}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → j ≤ n →
  local_data_structure_lattice_approximation_construction Z x a j m J → is_equivariant_with_constraint Z x a l Y → equivariant_projection Z x a j m J d → pairwise_approximate_independence (d + 1) Y fun E => l • algebraic_zeros_property W E

def refined_approximation_transfer : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R : ℝ≥0} {t J m d : ℝ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y r : reduction_structure_residue_map_module_structure W j}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → j ≤ n →
  local_data_structure_lattice_approximation_construction Z x a j m J → is_equivariant_with_constraint Z x a l Y → eqv_and_measurable_structure r → (Le r fun E => l • algebraic_zeros_property W E) → ge_pow_two Z x a r d → pairwise_approximate_independence (d + 1) r Y

def scaled_approximation_distance_bound_lattice_approximation_construction_3 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j Q : ℕ} [NeZero Q] {Δ : Type}
  {l θ R ρ : ℝ≥0} {t J m d ν : ℝ} {Z : product_finite_type → Δ} {x : Δ → ZMod Q} {a : W.M.F} {Y q : reduction_structure_residue_map_module_structure W j}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J →
  j ≤ n → local_data_structure_lattice_approximation_construction Z x a j m J → is_equivariant_with_constraint Z x a l Y → eqv_and_measurable_structure q → 1 ≤ ρ → (∀ E, proper_analytic_action_data E → hermitian_norm (q E) ≤ 2 * ρ * l * t) →
  eqv_and_measurable_structure (closed_under W l q) → is_analytic_transition Z x a q m J d → (∀ E, proper_analytic_action_data E → hermitian_norm (proj_onto_special_set (Y E)) ≤ ν) →
  pairwise_approximate_independence (d + 1 + 2 * √(6 * ρ * l * t * ν)) Y (closed_under W l q)

def equivalence_class_approximation_package : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j Q : ℕ} [NeZero Q]
  {l θ R : ℝ≥0} (ρ : ℝ≥0) {t J m e : ℝ} {X : product_finite_type → ZMod Q} {a : W.M.F} {y : reduction_structure_residue_map_module_structure W j}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → j ≤ n →
  local_data_structure_lattice_approximation_construction X id a j m J → Eqv y → (p : ℝ) ^ n ≤ m →
  (∀ E : product_finite_type → ZMod (p ^ n), proper_analytic_action_data E → probability_x (fun ω => E ω ≠ real_span_lie _ (term_inv X) ω) ≤ J⁻¹ ^ 4 / 2 → dist a (y.up n E) ≤ e) →
  equivariant_projection X id (ρ • a) j m J (2 * ρ * e) ∧
  (∀ (r : reduction_structure_residue_map_module_structure W j) (c : ℝ), Eqv r → Le r (fun E => l • algebraic_zeros_property W E) → pairwise_approximate_independence c r (fun E => ρ • y E) →
    ge_pow_two X id (ρ • a) r (c + 2 * ρ * e + 1)) ∧
  ∀ (q : reduction_structure_residue_map_module_structure W j) (b : ℝ), pairwise_approximate_independence b y q → is_analytic_transition X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e))

def dense_box_approximation_property : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0} {t J η : ℝ}
  {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant},
  parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) →
  (∀ i < n, c.name i ∈ I) →
  good_bound_structure_ackermann_iterate_bounds_3 L c I 0 (epsilon_bound_lo η l • algebraic_zeros_property W fun ω (i : Fin n) => c.X i ω)

def sum_decomposition_by_erase : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {σ Γ : Type} [Fintype σ] [DecidableEq σ]
  {Z : σ → product_finite_type → Γ} {x : σ → W.M.F} {s : Finset σ} {i : σ}, mutually_independent Z → (∀ α, is_nonpositive_on_special_set (x α) ∧ stabilizer_of_fixed_point (Z α) (x α)) → i ∈ s →
  box_finset_sum s x = x i ⊞₂ box_finset_sum (s.erase i) x

def linear_combination_distributes_over_sum_lattice_approximation_construction_3 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : dense_data_structure W} (L : step_finite_decomposition D η l) {c : Fin k → ℤ} {E : product_finite_type → ZMod (p ^ n)} {Z : product_finite_type → Δ} {y : Fin k → W.M.F},
  probabilistic_independence_bounds.sieve_parameter_conditions p η l → j ≤ n → (Function.Injective fun i => (c i : ZMod p)) → proper_analytic_action_data E → Indep E Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
  ∀ (α : ℝ≥0) (s : ℤ), morphism_evaluation_at_points p c (fun v => α • (L.G j).up n E ⊞₂ y v) s = ((k : ℝ≥0) * α) • (L.G j).up n E ⊞₂ morphism_evaluation_at_points p c y s

def two_level_sum_decomposition_and_distance : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j k : ℕ} {l : ℝ≥0} {η : ℝ} {Δ : Type}
  {D : dense_data_structure W} (L : step_finite_decomposition D η l) {c : Fin k → ℤ} {E₁ E₂ : product_finite_type → ZMod (p ^ n)} {Z : product_finite_type → Δ} {y : Fin k → W.M.F}
  {x : ℤ → W.M.F}, probabilistic_independence_bounds.sieve_parameter_conditions p η l → j < n → 3 ≤ k → (Function.Injective fun i => (c i : ZMod p)) →
  proper_analytic_action_data (computable_pair_computable_function_closure_5_2 E₁ E₂) → Indep (computable_pair_computable_function_closure_5_2 E₁ E₂) Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
  (∀ s, x s = epsilon_bound_lo η l • (L.G (j + 1)).up n (linear_form_shift E₁ E₂ s) ⊞₂ epsilon_bound_lo η l • (L.G j).up n E₂) → ∀ s : ℤ,
  morphism_evaluation_at_points p c (fun v => x (c v) ⊞₂ y v) s = morphism_evaluation_at_points p c (fun v => x (c v)) s ⊞₂ morphism_evaluation_at_points p c y s ∧
    dist (morphism_evaluation_at_points p c (fun v => x (c v)) s) ((k : ℝ≥0) • x s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2

def polynomial_coefficient_update {N n : ℕ} (E : product_finite_type → Fin (n + 1) → ZMod N) (i : Fin n) (v : ℤ) : product_finite_type → Fin n → ZMod N :=
  fun ω a => if a = i then E ω a.castSucc + v * E ω i.succ else E ω a.castSucc

def evaluation_restriction_shift_and_lift_properties : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n k : ℕ} {l : ℝ≥0} {t η : ℝ}
  {Δ : Type} {D : dense_data_structure W} (L : step_finite_decomposition D η l) {c : Fin k → ℤ} {E : product_finite_type → Fin (n + 1) → ZMod (p ^ n)} {Z : product_finite_type → Δ}
  {y : Fin k → W.M.F} (i : Fin n), probabilistic_independence_bounds.sieve_parameter_conditions p η l → 0 < t → η ≤ t⁻¹ ^ 2 → 3 ≤ k → (l : ℝ) ≤ k →
  (Function.Injective fun a => (c a : ZMod p)) → proper_analytic_action_data E → Indep E Z → (∀ v, stabilizer_of_fixed_point Z (y v)) →
  dist ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p c (fun v => g_interpolation_def L n (polynomial_coefficient_update E i (c v)) ⊞₂ y v) 0)
    (g_interpolation_def L n (polynomial_coefficient_update E i 0) ⊞₂ (k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p c y 0) ≤ 2 / t

def coefficient_perturbation_distance_bound : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant}
  {u : W.M.F} (i : Fin n) (v : ℕ) {E : product_finite_type → Fin (n + 1) → ZMod (p ^ n)}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → (∀ i ≤ n, c.name i ∈ I) → stabilizer_of_fixed_point (prime_homogeneity_conjecture I) u →
  good_bound_structure_ackermann_iterate_bounds_3 L c I δ u → (v : ℝ) ≤ J ^ 40 → proper_analytic_action_data E → Indep E (prime_homogeneity_conjecture I) →
  dist (g_interpolation_def L n (polynomial_coefficient_update (fun ω a => E ω a + real_span_lie _ (term_inv (c.X a)) ω) i v) ⊞₂ (c.box i).g v • u)
    (g_interpolation_def L n (polynomial_coefficient_update E i v) ⊞₂ (c.box i).g v • u) ≤ δ + 1 / 2

def extend_independent_family : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n k : ℕ} {l θ R : ℝ≥0}
  {t J η δ : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant}
  {u : W.M.F} (i : Fin n) (v : Fin k → ℕ), parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l →
  (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) → (∀ i, 2 ≤ q i) → η ≤ t⁻¹ ^ 2 → (∀ i ≤ n, c.name i ∈ I) → stabilizer_of_fixed_point (prime_homogeneity_conjecture I) u →
  good_bound_structure_ackermann_iterate_bounds_3 L c I δ u → 3 ≤ k → (l : ℝ) ≤ k → (∀ a, (v a : ℝ) ≤ J ^ 40) → (Function.Injective fun a => (v a : ZMod p)) →
  stabilizer_of_fixed_point (prime_homogeneity_conjecture I) ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0) ∧
    good_bound_structure_ackermann_iterate_bounds_3 L c I (δ + 2) ((k : ℝ≥0)⁻¹ • morphism_evaluation_at_points p (fun a => (v a : ℤ)) (fun a => (c.box i).g (v a) • u) 0)

def renaming_approximation_bounds : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n : ℕ} {l θ R : ℝ≥0}
  {t J m η δ e : ℝ} {D : dense_data_structure W} (L : step_finite_decomposition D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : chain_of_boxes n q) {I : Finset pair_index_type_entropy_decomposition_determinant}
  {u : W.M.F}, parameter_constraints_germ_weight_and_complexity_bounds p n l θ R t J → probabilistic_independence_bounds.sieve_parameter_conditions p η l → (∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) →
  (∀ i, 2 ≤ q i) → (∀ i < n, c.name i ∈ I) → c.name n ∉ I → stabilizer_of_fixed_point (prime_homogeneity_conjecture I) u → good_bound_structure_ackermann_iterate_bounds_3 L c I δ u →
  (∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) → m * J ^ 5 ≤ q n → (n : ℝ) ≤ J → ∀ (i : Fin n) (x : _ → ZMod (q i)),
  x ∘ prime_homogeneity_conjecture (insert (c.name n) I) = c.X i →
  equivariant_projection (prime_homogeneity_conjecture (insert (c.name n) I)) x ((l / epsilon_bound_lo η l) • u) (n - i) m J (4 * n * e) ∧
    ge_pow_two (prime_homogeneity_conjecture (insert (c.name n) I)) x ((l / epsilon_bound_lo η l) • u) (fun E => l • L.G (n - i) E) (2 * δ)

end bounded_height_framework_2.E.lattice_approximation_construction
