import Proofs.equiv_polynomial_axioms
import Proofs.measurable_composition_laws

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E.uniform_scaling_bound
open MvPolynomial arithmetical_definability arithmetical_definability.construction_data_bounded_families_cusp_forms arithmetical_definability.analytic_predicate_morphism_closure derivation_frame_existence.primcodable_structure.measurability_and_transfer
section
variable (K : full_closure_structure) (P : equiv_ring_operations_closed) {Γ Δ : low_rank_decomposition_circuit_complexity_encoding_3} {V J : Γ.α → Type} [∀ a, has_injective_code (V a)] [∀ a, has_injective_code (J a)]
  {A B : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ}

theorem congruent_function_extension (h : transcendence_period_bounds Γ A) (e : ∀ a, B a = A a) : transcendence_period_bounds Γ B := (funext e : B = A) ▸ h
theorem fin_n_vector {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℂ) : rename f p = aeval (fun i => (X (f i) : MvPolynomial τ ℂ)) p :=
  DFunLike.congr_fun (algHom_ext fun i => by rw [rename_X, aeval_X] : rename f = aeval fun i => (X (f i) : MvPolynomial τ ℂ)) p
include K in
theorem conditional_select (h : ∀ Δ σ, homogeneous_injective_system Γ Δ σ → ∀ j : ∀ b, J (σ b), flatness_data Δ j → transcendence_period_bounds Δ fun b => G (σ b) (j b)) : approximation_transfer_3 Γ G :=
  h _ _ (left_projection_relation K Γ J) _ (snd_on_left_injection K Γ J)
include K in
theorem well_defined_under_index_map {σ : Δ.α → Γ.α} (m : homogeneous_injective_system Γ Δ σ) (h : approximation_transfer_3 Γ G) {j : ∀ b, J (σ b)} (hj : flatness_data Δ j) : transcendence_period_bounds Δ fun b => G (σ b) (j b) :=
  (analytic_shift K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : adic_completion_fundamentals Γ V)
include P t
theorem variable_polynomials_well_defined {i : ∀ a, V a} (h : flatness_data Γ i) : transcendence_period_bounds Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem constant_polynomial_is_bounded {F : Γ.α → ℂ} (h : bounded_degree_condition_witness_weighted_valuation Γ F) : transcendence_period_bounds Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem sum_of_well_defined_families (h : transcendence_period_bounds Γ A) (h' : transcendence_period_bounds Γ B) : transcendence_period_bounds Γ fun a => A a + B a := ((P.1 Γ V t).2.2.1 A B h h').1
variable [∀ a, Fintype (J a)] (t' : adic_completion_fundamentals Γ J)
include t'
theorem sum_of_bounded_is_bounded (h : approximation_transfer_3 Γ G) : transcendence_period_bounds Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem aeval_rename_2 (h : approximation_transfer_3 Γ G) {f : ∀ a, MvPolynomial (J a) ℂ} (hf : transcendence_period_bounds Γ f) : transcendence_period_bounds Γ fun a => aeval (G a) (f a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.1 f hf
end

variable (K : full_closure_structure) (P : equiv_ring_operations_closed) {Γ : low_rank_decomposition_circuit_complexity_encoding_3} {s N : Γ.α → ℕ} (hs : prime_ideal_with_homogeneous_conditions Γ s) (hN : prime_ideal_with_homogeneous_conditions Γ N)
include K hs hN
theorem construction_exists : adic_completion_fundamentals Γ fun a => tree_node_tree_pullback_submodule (s a) (N a) := fin_suffix K (filtered_measure K (nat_val_add K hs (const_nat_is_pred 1))) (filtered_measure K hN)
include P

theorem of_well_defined {G : ∀ a, Fin (s a + 1) → exponential_map_posdef (N a) ℂ} (hG : approximation_transfer_3 Γ G) : transcendence_period_bounds Γ fun a => matrix_determinant_polynomial_ideal_saturation_main_theorems (G a) :=
  (P.1 Γ _ (construction_exists K hs hN)).2.2.2.1 (fun a => s a + 1) (fun a u => rename (fun i => (u.2, i)) (G a u.1)) (nat_val_add K hs (const_nat_is_pred 1))
    (conditional_select K fun Δ σ m u hu => congruent_function_extension (aeval_rename_2 P (indexed_family_pullback_along_sigma K m (construction_exists K hs hN)) (indexed_family_pullback_along_sigma K m (filtered_measure K hN)) (G := fun b i => X ((u b).2, i))
      (conditional_select K fun _ _ m' _ hi => variable_polynomials_well_defined P (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') (construction_exists K hs hN)) (vec_val_pair K (value_function_pullback_along_sigma K m' (measurable_pair_projections K hu).2) hi))
      (well_defined_under_index_map K m hG (measurable_pair_projections K hu).1)) fun _ => fin_n_vector _ _)

attribute [local irreducible] matrix_differential_operator_ideal_saturation_main_theorems matrix_substitution_polynomial build_triple transcendence_period_bounds bounded_degree_condition_witness_weighted_valuation formula_in_context flatness_data adic_completion_fundamentals
variable {F : ∀ a, approximate_eigen_valuation (s a) (N a) ℂ} (hF : transcendence_period_bounds Γ F)
include hF

theorem well_defined_well_defined_polynomial_families_3 {z : ∀ a, tree_node_tree_pullback_submodule (s a) (N a) → ℂ} (hz : vec_2 Γ z) : transcendence_period_bounds Γ fun a => build_triple (F a) (z a) := by
  refine congruent_function_extension (aeval_rename_2 P (filtered_measure K hN) (construction_exists K hs hN) (G := fun a q => if q.1 = 0 then X q.2 else C (z a q)) (conditional_select K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [build_triple]
  have c : formula_in_context Δ fun b => (q b).1 = 0 := pred_iff_subst (nat_val_le_is_prop K (vec_val_fin_to_nat_valued K (measurable_pair_projections K hq).1) (const_nat_is_pred 0)) fun b => by
    rw [Nat.le_zero, Fin.ext_iff]
    rfl
  have t := indexed_family_pullback_along_sigma K m (filtered_measure K hN)
  refine congruent_function_extension (sum_of_well_defined_families P t (mat_mul K (constant_polynomial_is_bounded P t ((K.morphism_encodability_closure.1 Δ _ _ (analytic_one K Δ) (constant_bound_in_T K Δ)).2.2.2.2.2 _ c)) (variable_polynomials_well_defined P t (measurable_pair_projections K hq).2))
    (constant_polynomial_is_bounded P t ((K.morphism_encodability_closure.1 Δ _ _ (constant_bound_in_T K Δ) (analytic_apply_shift K m hz hq)).2.2.2.2.2 _ c))) fun b => ?_
  split_ifs <;> simp

variable {g : ∀ a, Matrix (Fin (N a)) (Fin (N a)) ℂ} (hg : vec_2 Γ fun a (u : Fin (N a) × Fin (N a)) => g a u.1 u.2)
include hg

theorem well_defined_well_defined_polynomial_families_4 : transcendence_period_bounds Γ fun a => matrix_substitution_polynomial (g a) (F a) := by
  refine congruent_function_extension (aeval_rename_2 P (construction_exists K hs hN) (construction_exists K hs hN) (G := fun a q => ∑ j, C (g a q.2 j) * X (q.1, j)) (conditional_select K fun Δ σ m q hq => ?_) hF)
    fun a => by rw [matrix_substitution_polynomial]
  refine sum_of_bounded_is_bounded P (indexed_family_pullback_along_sigma K m (construction_exists K hs hN)) (indexed_family_pullback_along_sigma K m (filtered_measure K hN)) (G := fun b j => C (g (σ b) (q b).2 j) * X ((q b).1, j))
    (conditional_select K fun Θ τ m' j hj => ?_)
  have t := indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') (construction_exists K hs hN)
  have a := constant_polynomial_is_bounded P t (analytic_apply_shift K (morphism_composition_predicate_morphism_family_closure K m m') hg (vec_val_pair K (value_function_pullback_along_sigma K m' (measurable_pair_projections K hq).2) hj))
  have b := variable_polynomials_well_defined P t (vec_val_pair K (value_function_pullback_along_sigma K m' (measurable_pair_projections K hq).1) hj)
  exact mat_mul K a b

theorem well_defined_well_defined_polynomial_families_5 : transcendence_period_bounds Γ fun a => matrix_differential_operator_ideal_saturation_main_theorems (g a) (F a) := by
  refine congruent_function_extension (sum_of_bounded_is_bounded P (construction_exists K hs hN) (fin_suffix K (construction_exists K hs hN) (filtered_measure K hN))
    (G := fun a u => C (g a u.1.2 u.2) * (X (u.1.1, u.2) * pderiv u.1 (F a))) (conditional_select K fun Δ σ m u hu => ?_)) fun a => ?_
  · have t := indexed_family_pullback_along_sigma K m (construction_exists K hs hN)
    have h1 := (measurable_pair_projections K hu).1
    have a := constant_polynomial_is_bounded P t (analytic_apply_shift K m hg (vec_val_pair K (measurable_pair_projections K h1).2 (measurable_pair_projections K hu).2))
    have b := variable_polynomials_well_defined P t (vec_val_pair K (measurable_pair_projections K h1).1 (measurable_pair_projections K hu).2)
    have c := measurable_pderiv_polynomial K t (analytic_shift K m hF) h1
    exact mat_mul K a (mat_mul K b c)
  · simp only [matrix_differential_operator_ideal_saturation_main_theorems, Fintype.sum_prod_type]

omit hg in
theorem inj : formula_in_context Γ fun a => ∀ Y, matrix_differential_operator_ideal_saturation_main_theorems Y (F a) = 0 → Y = 0 := by
  have t := fin_suffix K (filtered_measure K hN) (filtered_measure K hN)
  refine pred_iff_subst (to_algebra_object K t (Φ := fun a y => (∀ x, eval x (matrix_differential_operator_ideal_saturation_main_theorems (Matrix.of fun i j => y (i, j)) (F a)) = 0) → ∀ u, y u = 0)
    fun Δ σ m y hy => implies_of_pred K ?_ ?_) fun a => ⟨fun h y e u => ?_, fun h Y e => ?_⟩
  · have q := well_defined_well_defined_polynomial_families_5 K P (natural_transform_pullback_morphism K m hs) (natural_transform_pullback_morphism K m hN) (F := fun b => F (σ b)) (analytic_shift K m hF) (g := fun b => Matrix.of fun i j => y b (i, j)) hy
    refine to_algebra_object K (indexed_family_pullback_along_sigma K m (construction_exists K hs hN)) (Φ := fun b x => eval x (matrix_differential_operator_ideal_saturation_main_theorems (Matrix.of fun i j => y b (i, j)) (F (σ b))) = 0)
      fun Θ τ m' x hx => ?_
    exact eq K (approx_eq_base_case K (indexed_family_pullback_along_sigma K (morphism_composition_predicate_morphism_family_closure K m m') (construction_exists K hs hN)) (analytic_shift K m' q) hx) (constant_bound_in_T K Θ)
  · exact forall_measurable K (indexed_family_pullback_along_sigma K m t) (Φ := fun b u => y b u = 0) fun Θ τ m' u hu => eq K (analytic_apply_shift K m' hy hu) (constant_bound_in_T K Θ)
  · exact congrFun (congrFun (h _ (MvPolynomial.funext fun x => (e x).trans (map_zero _).symm)) u.1) u.2
  · exact Matrix.ext fun i j => h (fun u => Y u.1 u.2) (fun x => (congrArg (eval x) e).trans (map_zero _)) (i, j)
end ideal_saturation_main_theorems.E.uniform_scaling_bound

namespace ideal_saturation_main_theorems.E
theorem main_composition_theorem_main_implication_chain_5_3 : analytic_data → equiv_ring_operations_closed → equiv_linear_algebra_axioms := fun f P _ _ _ hs hN =>
  ⟨fun _ h => uniform_scaling_bound.of_well_defined f.tofull_closure_structure P hs hN h, fun _ h => ⟨fun _ g => ⟨uniform_scaling_bound.well_defined_well_defined_polynomial_families_4 f.tofull_closure_structure P hs hN h g, uniform_scaling_bound.well_defined_well_defined_polynomial_families_5 f.tofull_closure_structure P hs hN h g⟩,
    fun _ z => uniform_scaling_bound.well_defined_well_defined_polynomial_families_3 f.tofull_closure_structure P hs hN h z, uniform_scaling_bound.inj f.tofull_closure_structure P hs hN h⟩⟩
end ideal_saturation_main_theorems.E
