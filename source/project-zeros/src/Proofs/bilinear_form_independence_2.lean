module
public import Proofs.galois_valuation_combining
public import Proofs.product_metric_space_dist
import Proofs.admissible_set_approximation
import Proofs.lipschitz_reduction_sieve
import Proofs.family_independence_lemmas
import Proofs.zmod_lift_independence
import Proofs.finset_sum_pair_ops
import Proofs.uniform_random_var_equiv
import Proofs.probabilistic_independence_bounds_4
import Proofs.kernel_equivariance_local
import Proofs.independent_family_props
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem zero_is_independent_and_has_property {Γ : Type} (Z : product_finite_type → Γ) : stabilizer_of_coloring Z (0 : h.W.M.F) ∧ is_nonpositive_on_special_set (0 : h.W.M.F) :=
  (admissible_set_property h Z).zero

theorem norm_sq_eq_sq_norm (x : h.W.M.F) : inner_product_form x x = norm_from_origin x ^ 2 := by
  unfold inner_product_form
  rw [dist_self]
  ring

theorem zero_right_id (x : h.W.M.F) : inner_product_form x 0 = 0 := by
  unfold inner_product_form norm_from_origin
  rw [dist_self]
  ring

theorem independent_components_pythagorean_and_exchange {Γ₁ Γ₂ : Type} {Z₁ : product_finite_type → Γ₁} {Z₂ : product_finite_type → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : stabilizer_of_coloring Z₁ a ∧ is_nonpositive_on_special_set a) (ha' : stabilizer_of_coloring Z₁ a' ∧ is_nonpositive_on_special_set a') (hb : stabilizer_of_coloring Z₂ b ∧ is_nonpositive_on_special_set b) (hb' : stabilizer_of_coloring Z₂ b' ∧ is_nonpositive_on_special_set b') :
    dist (a ⊞₂ b) (a' ⊞₂ b') ^ 2 = dist a a' ^ 2 + dist b b' ^ 2 ∧
      (a ⊞₂ b) ⊞₂ (a' ⊞₂ b') = (a ⊞₂ a') ⊞₂ (b ⊞₂ b') := by
  have hP : mutually_independent fun _ : Unit => shifted_pair Z₁ Z₂ := by
    refine ⟨fun _ => Loc.shifted_pair hi.1 hi.2.1, fun c => ?_⟩
    rw [Fintype.prod_unique]
    congr 1
    funext ω
    exact propext ⟨fun hω => hω default, fun hω u => by cases u; exact hω⟩
  have hS := independence_of_sum_injections hP (fun _ => hi)
  have huniv : (Finset.univ : Finset (Unit ⊕ Unit)) = {Sum.inl (), Sum.inr ()} := by
    ext x
    cases x <;> simp
  have kernel_nonzero_2 : (Sum.inl () : Unit ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have key := product_dist_and_shift h hS (x := Sum.elim (fun _ => a) (fun _ => b))
    (x' := Sum.elim (fun _ => a') (fun _ => b')) (fun k => by cases k; exacts [ha, hb])
    (fun k => by cases k; exacts [ha', hb'])
  rw [huniv] at key
  simp only [modular_pair_constructions.finset_sum_pair kernel_nonzero_2, Finset.sum_pair kernel_nonzero_2, Sum.elim_inl, Sum.elim_inr] at key
  exact key

theorem bilinear_form_additivity_bilinear_form_properties {Γ₁ Γ₂ : Type} {Z₁ : product_finite_type → Γ₁} {Z₂ : product_finite_type → Γ₂} (hi : Indep Z₁ Z₂) {a a' b b' : h.W.M.F}
    (ha : stabilizer_of_coloring Z₁ a ∧ is_nonpositive_on_special_set a) (ha' : stabilizer_of_coloring Z₁ a' ∧ is_nonpositive_on_special_set a') (hb : stabilizer_of_coloring Z₂ b ∧ is_nonpositive_on_special_set b) (hb' : stabilizer_of_coloring Z₂ b' ∧ is_nonpositive_on_special_set b') :
    inner_product_form (a ⊞₂ b) (a' ⊞₂ b') = inner_product_form a a' + inner_product_form b b' := by
  have h1 := (independent_components_pythagorean_and_exchange h hi ha ha' hb hb').1
  have h2 := (independent_components_pythagorean_and_exchange h hi ha (zero_is_independent_and_has_property h Z₁) hb (zero_is_independent_and_has_property h Z₂)).1
  have h3 := (independent_components_pythagorean_and_exchange h hi ha' (zero_is_independent_and_has_property h Z₁) hb' (zero_is_independent_and_has_property h Z₂)).1
  simp only [op_zero_right] at h2 h3
  simp only [inner_product_form, norm_from_origin]
  rw [h1, h2, h3]
  ring

theorem bilinear_form_sum_over_fintype {κ : Type} [Fintype κ] {Γ : κ → Type} {set_mapped_x : ∀ k, product_finite_type → Γ k} (hX : mutually_independent set_mapped_x)
    (a b : κ → h.W.M.F) (ha : ∀ k, stabilizer_of_coloring (set_mapped_x k) (a k) ∧ is_nonpositive_on_special_set (a k)) (hb : ∀ k, stabilizer_of_coloring (set_mapped_x k) (b k) ∧ is_nonpositive_on_special_set (b k)) :
    inner_product_form (span_of_finset_pairwise Finset.univ a) (span_of_finset_pairwise Finset.univ b) = ∑ k, inner_product_form (a k) (b k) := by
  have hz : span_of_finset_pairwise Finset.univ (fun _ : κ => (0 : h.W.M.F)) = 0 := by
    unfold span_of_finset_pairwise
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons _ _ ih => simp only [List.map_cons, List.foldr_cons, ih, op_zero_right]
  have h0 : ∀ k, stabilizer_of_coloring (set_mapped_x k) (0 : h.W.M.F) ∧ is_nonpositive_on_special_set (0 : h.W.M.F) := fun k => zero_is_independent_and_has_property h (set_mapped_x k)
  have h1 := product_distance_squared h hX a b ha hb
  have h2 := product_distance_squared h hX a (fun _ => 0) ha h0
  have h3 := product_distance_squared h hX b (fun _ => 0) hb h0
  rw [hz] at h2 h3
  simp only [inner_product_form, norm_from_origin]
  rw [h1, h2, h3, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]

end additive_combinatorics_sieve.Field.field_galois_approximation.bilinear_form_properties

namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

variable {sc : sieve_parameter_context} {κ : Type} [Fintype κ] [DecidableEq κ] {M : κ → ℕ} [∀ k, NeZero (M k)]
  {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ k, w.valuation_lifting sc (M k) (a k)) {Θ : κ → Type} [∀ k, Fintype (Θ k)]
  [∀ k, DecidableEq (Θ k)] (X : ∀ k, product_finite_type → vec_mod_q w.D (M k)) (V : ∀ k, product_finite_type → Θ k) {Δ : Type} (Z : product_finite_type → Δ)
  (S : w.W.M.F)

theorem main_construction_data_additive_combinatorics_sieve.conditional_expectation_measurable_field_galois_approximation (hX : ∀ k, uniform_random_variable (X k)) :
    (∀ k, stabilizer_of_coloring (X k) (w.product_over_galois_family (J k) (X k)) ∧ is_nonpositive_on_special_set (w.product_over_galois_family (J k) (X k))) ∧
      stabilizer_of_coloring (fun o k => X k o) (w.product_over_indexed_galois_families J X) ∧ is_nonpositive_on_special_set (w.product_over_indexed_galois_families J X) := by
  have hk : ∀ k, stabilizer_of_coloring (X k) (w.product_over_galois_family (J k) (X k)) ∧ is_nonpositive_on_special_set (w.product_over_galois_family (J k) (X k)) := fun k =>
    (admissible_set_property w.tomasking_structure (X k)).span_of_finset_pairwise fun τ' _ =>
      ⟨(main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.output_satisfies w (J k τ').toapproximation_structure_field_sieve_construction).eqv.span_implies (hX k),
        (main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.output_satisfies w (J k τ').toapproximation_structure_field_sieve_construction).apply_satisfies _ (hX k)⟩
  exact ⟨hk, (admissible_set_property w.tomasking_structure (fun o k => X k o)).span_of_finset_pairwise fun k _ =>
    ⟨(hk k).1.mono fun ω ω' hω => congrFun hω k, (hk k).2⟩⟩

theorem main_construction_data_additive_combinatorics_sieve.joint_measurability_and_independence (h_sieve_params : uniform_random_variable fun o k => (X k o, V k o)) :
    (stabilizer_of_coloring (fun o k => (X k o, V k o)) (w.product_over_indexed_galois_families J X) ∧ is_nonpositive_on_special_set (w.product_over_indexed_galois_families J X)) ∧
      (stabilizer_of_coloring (fun o k => (X k o, V k o)) (kernel_quotient_path_construction w.W fun o k => V k o) ∧ is_nonpositive_on_special_set (kernel_quotient_path_construction w.W fun o k => V k o)) ∧
      Indep (fun o k => X k o) (fun o k => V k o) ∧
      (stabilizer_of_coloring (fun o k => X k o) (w.product_over_indexed_galois_families J X) ∧ is_nonpositive_on_special_set (w.product_over_indexed_galois_families J X)) ∧
      (stabilizer_of_coloring (fun o k => V k o) (kernel_quotient_path_construction w.W fun o k => V k o) ∧ is_nonpositive_on_special_set (kernel_quotient_path_construction w.W fun o k => V k o)) ∧
      Loc (fun o k => V k o) := by
  obtain ⟨hU, hE⟩ := indep_pi_iff.mp h_sieve_params
  have four_k_eq : ∀ k, uniform_random_variable (X k) := fun k => independent_family_measure.indep_fst (E := X k) (E' := V k) (hU k)
  have hy := (w.conditional_expectation_measurable_field_galois_approximation J X four_k_eq).2
  have h_analytic_2 : measurable_wrt (fun o k => X k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.fst (congrFun hω k)
  have dvr_unique : measurable_wrt (fun o k => V k o) (fun o k => (X k o, V k o)) := fun ω ω' hω =>
    funext fun k => congrArg Prod.snd (congrFun hω k)
  have h_lv_zero : Loc (fun o k => V k o) := Loc.pair_relation_base h_sieve_params.1 dvr_unique
  have h_height_bound_17 : stabilizer_of_coloring (fun o k => V k o) (kernel_quotient_path_construction w.W fun o k => V k o) ∧ is_nonpositive_on_special_set (kernel_quotient_path_construction w.W fun o k => V k o) :=
    ⟨W_Z_satisfies_predicate h_lv_zero, loc_implies_of_construction h_lv_zero⟩
  have hind : Indep (fun o k => X k o) (fun o k => V k o) :=
    independence_of_independent_families hE (A := X) (B := V) (fun k ω ω' hω => congrArg Prod.fst hω)
      (fun k ω ω' hω => congrArg Prod.snd hω) (fun k => uniform_random_variable.indep_2 (E := X k) (E' := V k) (hU k))
  exact ⟨⟨hy.1.mono h_analytic_2, hy.2⟩, ⟨h_height_bound_17.1.mono dvr_unique, h_height_bound_17.2⟩, hind, hy, h_height_bound_17, h_lv_zero⟩

theorem main_construction_data_additive_combinatorics_sieve.commute_conditional_exp_with_residual (h_sieve_params : uniform_random_variable fun o k => (X k o, V k o)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun o k => (X k o, V k o)) Z)
    (hS : is_nonpositive_on_special_set S ∧ stabilizer_of_coloring Z S) :
    (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) ⊞₂ S = (w.product_over_indexed_galois_families J X ⊞₂ S) ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o) := by
  obtain ⟨hyA, h_meas_indep, -⟩ := w.joint_measurability_and_independence J X V h_sieve_params
  have key := (bilinear_form_properties.independent_components_pythagorean_and_exchange w.tomasking_structure one_point_weighted_sum_probabilistic_independence_bounds hyA h_meas_indep ⟨hS.2, hS.1⟩ (bilinear_form_properties.zero_is_independent_and_has_property w.tomasking_structure Z)).2
  simp only [op_zero_right] at key
  exact key.symm

theorem main_construction_data_additive_combinatorics_sieve.distance_bound_with_log_card (h_sieve_params : uniform_random_variable fun o k => (X k o, V k o)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun o k => (X k o, V k o)) Z)
    (hS : is_nonpositive_on_special_set S ∧ stabilizer_of_coloring Z S) (N₀ : ℕ) {θ : ℝ}
    (hθ : ∀ k, inner_product_form (w.product_over_galois_family (J k) (X k)) (kernel_quotient_path_construction w.W (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o))) ≤ θ) :
    inner_product_form ((w.product_over_indexed_galois_families J X ⊞₂ S) ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o))
                        (kernel_quotient_path_construction w.W (fun o k => (basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o), V k o))) ≤
      ∑ k, Real.log (Fintype.card (Θ k)) + Fintype.card κ * θ := by
  rw [← w.commute_conditional_exp_with_residual J X V Z S h_sieve_params one_point_weighted_sum_probabilistic_independence_bounds hS]
  obtain ⟨hU, hE⟩ := indep_pi_iff.mp h_sieve_params
  have four_k_eq : ∀ k, uniform_random_variable (X k) := fun k => independent_family_measure.indep_fst (E := X k) (E' := V k) (hU k)
  have algebraic_indep_on : ∀ k, Indep (X k) (V k) := fun k => uniform_random_variable.indep_2 (E := X k) (E' := V k) (hU k)
  have h_measurable_field := (w.conditional_expectation_measurable_field_galois_approximation J X four_k_eq).1
  obtain ⟨hyA, h_meas_indep, -⟩ := w.joint_measurability_and_independence J X V h_sieve_params
  have hiv : ∀ k, measurable_wrt (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (X k) := fun k ω ω' hω => by
    simp only [main_construction_data_additive_combinatorics_sieve.twisted_module_map, hω]
  have sym_alg_map_eq : ∀ k, measurable_wrt (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k))
      (fun o => (X k o, V k o)) := fun k ω ω' hω => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hω
    exact Prod.ext (hiv k ω ω' h1) h2
  have h_norm_bound_38 : ∀ k, measurable_wrt (V k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.snd hω
  have hXE : ∀ k, measurable_wrt (X k) (fun o => (X k o, V k o)) := fun k ω ω' hω => congrArg Prod.fst hω
  have hLE : ∀ k, Loc (fun o => (X k o, V k o)) := fun k => (hU k).1
  have h_lv_zero : ∀ k, Loc (V k) := fun k => Loc.pair_relation_base (hLE k) (h_norm_bound_38 k)
  have finrank_mul_eq : ∀ k, Loc (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k)) := fun k =>
    Loc.pair_relation_base (hLE k) (sym_alg_map_eq k)
  have h_extend_scalars_2 : ∀ k, Loc (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) := fun k => Loc.pair_relation_base (four_k_eq k).1 (hiv k)
  have lin_indep_row : mutually_independent V := family_independence_from_indexed hE h_norm_bound_38
  have nonvanishing_poly : mutually_independent fun k => shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k) :=
    family_independence_from_indexed hE sym_alg_map_eq
  have h_height_bound_17 : kernel_quotient_path_construction w.W (fun o k => V k o) = span_of_finset_pairwise Finset.univ fun k => kernel_quotient_path_construction w.W (V k) :=
    (product_of_local_spaces w.tomasking_structure lin_indep_row h_lv_zero).symm
  have hF' : kernel_quotient_path_construction w.W (fun o k => (basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o), V k o)) =
      span_of_finset_pairwise Finset.univ fun k => kernel_quotient_path_construction w.W (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k)) :=
    (product_of_local_spaces w.tomasking_structure nonvanishing_poly finrank_mul_eq).symm
  have tau_eval_bound : ∀ k, stabilizer_of_coloring (fun o => (X k o, V k o)) (w.product_over_galois_family (J k) (X k)) ∧ is_nonpositive_on_special_set (w.product_over_galois_family (J k) (X k)) := fun k =>
    ⟨(h_measurable_field k).1.mono (hXE k), (h_measurable_field k).2⟩
  have h_theta_transformations : ∀ k, stabilizer_of_coloring (fun o => (X k o, V k o)) (kernel_quotient_path_construction w.W (V k)) ∧ is_nonpositive_on_special_set (kernel_quotient_path_construction w.W (V k)) := fun k =>
    ⟨(W_Z_satisfies_predicate (h_lv_zero k)).mono (h_norm_bound_38 k), loc_implies_of_construction (h_lv_zero k)⟩
  have hP : w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o) =
      span_of_finset_pairwise Finset.univ fun k => w.product_over_galois_family (J k) (X k) ⊞₂ kernel_quotient_path_construction w.W (V k) := by
    rw [h_height_bound_17]
    exact product_add_distributes w.tomasking_structure hE _ _ tau_eval_bound h_theta_transformations
  have hPc : stabilizer_of_coloring (fun o k => (X k o, V k o)) (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) ∧
      is_nonpositive_on_special_set (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) :=
    (admissible_set_property w.tomasking_structure _).box _ hyA _ h_meas_indep
  have h_continuity_positive : Loc (fun o k => (basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o), V k o)) :=
    Loc.pair_relation_base h_sieve_params.1 fun ω ω' hω => funext fun k => sym_alg_map_eq k ω ω' (congrFun hω k)
  have fderiv_continuous : stabilizer_of_coloring (fun o k => (X k o, V k o)) (kernel_quotient_path_construction w.W (fun o k => (basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o), V k o))) ∧
      is_nonpositive_on_special_set (kernel_quotient_path_construction w.W (fun o k => (basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o), V k o))) :=
    ⟨(W_Z_satisfies_predicate h_continuity_positive).mono fun ω ω' hω => funext fun k => sym_alg_map_eq k ω ω' (congrFun hω k), loc_implies_of_construction h_continuity_positive⟩
  have e1 := bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties w.tomasking_structure one_point_weighted_sum_probabilistic_independence_bounds hPc fderiv_continuous ⟨hS.2, hS.1⟩ (bilinear_form_properties.zero_is_independent_and_has_property w.tomasking_structure Z)
  rw [op_zero_right, bilinear_form_properties.zero_right_id, add_zero] at e1
  rw [e1, hP, hF']
  have h_q_exists_6 : ∀ k, stabilizer_of_coloring (fun o => (X k o, V k o))
      (kernel_quotient_path_construction w.W (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k))) ∧
      is_nonpositive_on_special_set (kernel_quotient_path_construction w.W (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k))) := fun k =>
    ⟨(W_Z_satisfies_predicate (finrank_mul_eq k)).mono (sym_alg_map_eq k), loc_implies_of_construction (finrank_mul_eq k)⟩
  rw [bilinear_form_properties.bilinear_form_sum_over_fintype w.tomasking_structure hE _ _ (fun k => (admissible_set_property w.tomasking_structure _).box _ (tau_eval_bound k) _ (h_theta_transformations k))
    h_q_exists_6]
  have hk : ∀ k, inner_product_form (w.product_over_galois_family (J k) (X k) ⊞₂ kernel_quotient_path_construction w.W (V k))
      (kernel_quotient_path_construction w.W (shifted_pair (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k))) ≤
      θ + Real.log (Fintype.card (Θ k)) := by
    intro k
    have h_diag_result : Indep (fun o => basis_repr_to_zmod (w.basis_poly_term 1) N₀ (w.twisted_module_map 1 (X k) o)) (V k) :=
      (algebraic_indep_on k).mono (hiv k) fun _ _ h => h
    rw [(indep_pair_map_add_and_orthogonal (W := w.W) h_diag_result).1]
    rw [bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties w.tomasking_structure (algebraic_indep_on k) (h_measurable_field k) ⟨W_Z_satisfies_predicate (h_extend_scalars_2 k) |>.mono (hiv k), loc_implies_of_construction (h_extend_scalars_2 k)⟩
      ⟨W_Z_satisfies_predicate (h_lv_zero k), loc_implies_of_construction (h_lv_zero k)⟩ ⟨W_Z_satisfies_predicate (h_lv_zero k), loc_implies_of_construction (h_lv_zero k)⟩]
    rw [bilinear_form_properties.norm_sq_eq_sq_norm, norm_sq_W_eq_H (h_lv_zero k)]
    exact add_le_add (hθ k) (additive_combinatorics_sieve.entropy_upper_bound_log_card (h_lv_zero k))
  refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem main_construction_data_additive_combinatorics_sieve.variance_decomposition_field_galois_approximation (h_sieve_params : uniform_random_variable fun o k => (X k o, V k o)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun o k => (X k o, V k o)) Z)
    (hS : is_nonpositive_on_special_set S ∧ stabilizer_of_coloring Z S) :
    norm_from_origin ((w.product_over_indexed_galois_families J X ⊞₂ S) ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) ^ 2 =
      norm_from_origin (w.product_over_indexed_galois_families J X) ^ 2 + norm_from_origin S ^ 2 + H (fun o k => V k o) := by
  rw [← w.commute_conditional_exp_with_residual J X V Z S h_sieve_params one_point_weighted_sum_probabilistic_independence_bounds hS]
  obtain ⟨hyA, h_meas_indep, hind, h_dist, h_measurability, h_lv_zero⟩ := w.joint_measurability_and_independence J X V h_sieve_params
  have hPc : stabilizer_of_coloring (fun o k => (X k o, V k o)) (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) ∧
      is_nonpositive_on_special_set (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) :=
    (admissible_set_property w.tomasking_structure _).box _ hyA _ h_meas_indep
  have e1 := bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties w.tomasking_structure one_point_weighted_sum_probabilistic_independence_bounds hPc hPc ⟨hS.2, hS.1⟩ ⟨hS.2, hS.1⟩
  have e2 := bilinear_form_properties.bilinear_form_additivity_bilinear_form_properties w.tomasking_structure hind h_dist h_dist h_measurability h_measurability
  simp only [bilinear_form_properties.norm_sq_eq_sq_norm] at e1 e2
  rw [e1, e2, norm_sq_W_eq_H h_lv_zero]
  ring

theorem main_construction_data_additive_combinatorics_sieve.commute_conditional_exp_residual_S (h_sieve_params : uniform_random_variable fun o k => (X k o, V k o)) (one_point_weighted_sum_probabilistic_independence_bounds : Indep (fun o k => (X k o, V k o)) Z)
    (hS : is_nonpositive_on_special_set S ∧ stabilizer_of_coloring Z S) :
    (w.product_over_indexed_galois_families J X ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o)) ⊞₂ S = (w.product_over_indexed_galois_families J X ⊞₂ S) ⊞₂ kernel_quotient_path_construction w.W (fun o k => V k o) :=
  w.commute_conditional_exp_with_residual J X V Z S h_sieve_params one_point_weighted_sum_probabilistic_independence_bounds hS

end additive_combinatorics_sieve.Field.field_galois_approximation

