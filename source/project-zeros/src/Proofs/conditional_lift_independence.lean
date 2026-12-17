module

public import Proofs.teichmuller_witt_lift
public import Proofs.finprod_independent_family

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence

def def_height_bounds_and_constructions_3 (G : modular_function_space W j) (c : Prop) [Decidable c] : modular_function_space W (j + 1) :=
  fun L => if c then lift_one_plus G L else G.up (j + 1) L

theorem product_expansion_via_conditional_lift (G : modular_function_space W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) :
    modify_mf_on_subset G g s d = span_of_finset_pairwise (Finset.range d) fun l => def_height_bounds_and_constructions_3 G (l ∈ s) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l)) := rfl

theorem conditional_lift_true_eq_keep (G : modular_function_space W j) {c : Prop} [Decidable c] (hc : c) : def_height_bounds_and_constructions_3 G c = lift_one_plus G :=
  funext fun _ => by simp [def_height_bounds_and_constructions_3, hc]

theorem conditional_lift_false_eq_up (G : modular_function_space W j) {c : Prop} [Decidable c] (hc : ¬c) : def_height_bounds_and_constructions_3 G c = G.up (j + 1) :=
  funext fun _ => by simp [def_height_bounds_and_constructions_3, hc]

theorem composed_map_independence (g : transfer_structure_congruence p j) (l : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l)) := nonzero_implies_independent (endo_coeff_nonzero g l)

theorem independence_of_family_from_finset (g : transfer_structure_congruence p j) (s : Finset ℕ) : mutually_independent fun i : s => lift_to_zmod_p_pow (no_bad_pair_up_to_r g i) :=
  (indep_pi_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_3 g (Function.Embedding.subtype (· ∈ s)))).2

theorem independence_of_finite_family {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) : mutually_independent fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (indep_pi_iff.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem equidistributed_pair_iff {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → product_finite_type → Γ} (hE : uniform_random_variable fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    uniform_random_variable (shifted_pair (E a) (E b)) :=
  hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem independence_via_updated_family {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    uniform_random_variable fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have kernel_nonzero_2 : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w kernel_nonzero_2 (by simpa [F] using congrFun hvw i)
    · exact kernel_nonzero_2 i hi
  convert hE.comp (equiv_is_valid (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem box_invariance_under_linear_shift {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (product_finite_type → Γ) → W.M.F} (hxy : Le x y)
    {L L' : product_finite_type → Γ} (hL : uniform_random_variable (shifted_pair L L')) (k : ℕ) :
    normed_smul_metric_space.box (x fun ω => L ω + k * L' ω) (y L') = normed_smul_metric_space.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : uniform_random_variable (shifted_pair (fun ω => L ω + k * L' ω) L') := hL.comp (equiv_is_valid
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem binary_form_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    submodule_x q ι (∑ β, c β • a β) = integral_step_def c fun β => submodule_x q ι (a β) := by
  funext ω
  simp only [submodule_x, integral_step_def]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem update_row_commutes {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → product_finite_type → R) (a : σ) (r : σ → R) :
    (fun α => integral_step_def (M.updateRow a r α) E) = Function.update (fun α => integral_step_def (M α) E) a (integral_step_def r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : product_finite_type → ZMod (p ^ (j + 1))}

include h hG

theorem satisfies_property_independent_family_triangular_decomposition : eqv_and_measurable_structure (def_height_bounds_and_constructions_3 G c) :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.transform_G_has_property h else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).1

theorem unit_scaling_invariant (β : (ZMod (p ^ (j + 1)))ˣ) (hL : uniform_random_variable L) :
    def_height_bounds_and_constructions_3 G c (fun ω => β * L ω) = def_height_bounds_and_constructions_3 G c L :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.gauss_sum_unit_mul_invariance h β hL
  else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).2.2.2.1 β L hL

theorem dyadic_indicator_sum_bound (hc : c → c') : Le (def_height_bounds_and_constructions_3 G c) (def_height_bounds_and_constructions_3 G c') := by
  by_cases h1 : c
  · rw [conditional_lift_true_eq_keep G h1, conditional_lift_true_eq_keep G (hc h1)]; exact hG.gauss_sum_le_self h
  · rw [conditional_lift_false_eq_up G h1]
    by_cases h2 : c'
    · rw [conditional_lift_true_eq_keep G h2]; exact hG.up_le_lift_one_plus
    · rw [conditional_lift_false_eq_up G h2]; exact (hG.G_up_properties h (Nat.le_succ j)).2.1

theorem le_W_x : Le (def_height_bounds_and_constructions_3 G c) (kernel_quotient_path_construction W) :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.gauss_sum_le_W_bound h else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).2.2.1

theorem add_pL_invariance (hL : uniform_random_variable (shifted_pair L L')) :
    def_height_bounds_and_constructions_3 G c (fun ω => L ω + p * L' ω) ⊞₂ def_height_bounds_and_constructions_3 G c' L' = def_height_bounds_and_constructions_3 G c L ⊞₂ def_height_bounds_and_constructions_3 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact box_invariance_under_linear_shift (dyadic_indicator_sum_bound h hG (fun _ => hd)) hL p
    · rw [conditional_lift_true_eq_keep G hc, conditional_lift_false_eq_up G hd]; exact hG.gauss_sum_shift_by_p h hL
  · exact box_invariance_under_linear_shift (dyadic_indicator_sum_bound h hG (fun e => absurd e hc)) hL p

theorem grid_endpoint_in_set (hL : uniform_random_variable L) : is_nonpositive_on_special_set (def_height_bounds_and_constructions_3 G c L) ∧ stabilizer_of_coloring L (def_height_bounds_and_constructions_3 G c L) :=
  ⟨(satisfies_property_independent_family_triangular_decomposition h hG).apply_satisfies L hL, fun g hg => by rw [(satisfies_property_independent_family_triangular_decomposition h hG).eqv g L hL, hg]⟩

theorem row_update_preserves_product {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : def_height_bounds_and_constructions_3 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ def_height_bounds_and_constructions_3 G (b ∈ s) (E b) =
      def_height_bounds_and_constructions_3 G (a ∈ s) (E a) ⊞₂ def_height_bounds_and_constructions_3 G (b ∈ s) (E b))
    {E' : σ → product_finite_type → ZMod (p ^ (j + 1))}
    (h_k_exists_2 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    uniform_random_variable (fun ω α => E' α ω) ∧
      span_of_finset_pairwise Finset.univ (fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (E' α)) =
        span_of_finset_pairwise Finset.univ fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (E α) := by
  have hU : uniform_random_variable (fun ω α => E' α ω) := h_k_exists_2 ▸ independence_via_updated_family hE a (fun v => v a + m * v b)
    fun v w kernel_nonzero_2 hvw => add_right_cancel (kernel_nonzero_2 b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → product_finite_type → _}, (uniform_random_variable fun ω α => F α ω) →
      independent_family_independent_family_triangular_decomposition Finset.univ fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (F α) := fun hF =>
    independent_family_measure_property (independence_of_finite_family hF) fun i _ => grid_endpoint_in_set h hG ((indep_pi_iff.1 hF).1 i)
  rw [(fl hU).finprod_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).finprod_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst h_k_exists_2
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact finset_sum_congr_modular_pair_constructions fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem unit_matrix_preserves_product {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, tensor_decomposition_constrained p 0 (M a b) = 0) :
    span_of_finset_pairwise Finset.univ (fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (integral_step_def (M α) E)) =
      span_of_finset_pairwise Finset.univ fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (E α) := by
  have additive_zeta_cone_embedding : ∀ a b, integral_step_def (a + b) E = fun ω => integral_step_def a E ω + integral_step_def b E ω :=
    fun a b => funext fun ω => by simp [integral_step_def, add_mul, Finset.sum_add_distrib]
  have eval_smul_scalar : ∀ t (a : σ → _), integral_step_def (t • a) E = fun ω => t * integral_step_def a E ω :=
    fun t a => funext fun ω => by simp [integral_step_def, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => integral_step_def (g.updateRow l r β) E ω) = integral_step_def (g l) E ω),
      (uniform_random_variable fun ω α => integral_step_def (g.updateRow l r α) E ω) → uniform_random_variable fun ω α => integral_step_def (g α) E ω := by
    intro g l r φ hφ hw hn
    convert independence_via_updated_family hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have conjunction_of_hyp : uniform_random_variable fun ω α => integral_step_def (M α) E ω := by
    convert hE.comp (equiv_is_valid (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine unit_matrix_row_operation_closure s (fun g => (uniform_random_variable fun ω α => integral_step_def (g α) E ω) →
      span_of_finset_pairwise Finset.univ (fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (integral_step_def (g α) E)) =
        span_of_finset_pairwise Finset.univ fun α => def_height_bounds_and_constructions_3 G (α ∈ s) (E α))
    (fun _ => finset_sum_congr_modular_pair_constructions fun α _ => by
      rw [show integral_step_def ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [integral_step_def, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs conjunction_of_hyp
  · intro g l β ih hn
    have hp : uniform_random_variable fun ω α => integral_step_def (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [eval_smul_scalar]) hn
    rw [← ih hp]
    refine finset_sum_congr_modular_pair_constructions fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, eval_smul_scalar]; exact unit_scaling_invariant h hG β ((indep_pi_iff.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' aeval_gen_zero ih hn
    have hp : uniform_random_variable fun ω α => integral_step_def (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w boolean_component_weight hvw => sub_left_inj.1 (boolean_component_weight l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, additive_zeta_cone_embedding]) hn
    rw [← ih hp]
    refine (row_update_preserves_product h hG s hp hll' 1 ?_ ?_).2
    · have hle := dyadic_indicator_sum_bound h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (equidistributed_pair_iff hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, additive_zeta_cone_embedding, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : uniform_random_variable fun ω α => integral_step_def (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w boolean_component_weight hvw => sub_left_inj.1 (boolean_component_weight l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, additive_zeta_cone_embedding, eval_smul_scalar]) hn
    rw [← ih hp]
    refine (row_update_preserves_product h hG s hp hll' p (add_pL_invariance h hG (equidistributed_pair_iff hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, additive_zeta_cone_embedding, eval_smul_scalar, Matrix.updateRow_ne]

theorem of_composition_independent_family_triangular_decomposition (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    independent_family_independent_family_triangular_decomposition s fun l => def_height_bounds_and_constructions_3 G (c l) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g l)) :=
  independent_family_measure_property (independence_of_family_from_finset g s) fun i _ => grid_endpoint_in_set h hG (composed_map_independence g i)

theorem permutation_invariance_independent_family_triangular_decomposition_3 (g : transfer_structure_congruence p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    modify_mf_on_subset G g s d = span_of_finset_pairwise Finset.univ fun α : Fin d => def_height_bounds_and_constructions_3 G ((π α : ℕ) ∈ s) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g (π α))) := by
  have hfl : independent_family_independent_family_triangular_decomposition Finset.univ fun α : Fin d => def_height_bounds_and_constructions_3 G ((α : ℕ) ∈ s) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g α)) :=
    independent_family_measure_property (independence_of_finite_family (independent_family_from_embedding_probabilistic_independence_bounds_3 g Fin.valEmbedding)) fun i _ => grid_endpoint_in_set h hG (composed_map_independence g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [product_expansion_via_conditional_lift, hr, independent_family_independent_family_triangular_decomposition.map _ (of_composition_independent_family_triangular_decomposition h hG g _ (· ∈ s))]
  have e := independent_family_independent_family_triangular_decomposition.map (s := Finset.univ)
    (u := fun α : Fin d => def_height_bounds_and_constructions_3 G ((α : ℕ) ∈ s) (lift_to_zmod_p_pow (no_bad_pair_up_to_r g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem equivalence_invariance {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {d : ℕ} {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)}
    (ha : sc_good_map_lattice g s d term_index_type) (ha' : sc_good_map_lattice g' s' d term_index_type) : modify_mf_on_subset G g' s' d = modify_mf_on_subset G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := span_equality_invertible_matrix ha ha'
  have hU := independent_family_from_embedding_probabilistic_independence_bounds_3 g (Fin.valEmbedding (n := d))
  rw [permutation_invariance_independent_family_triangular_decomposition_3 h hG g' s' π, permutation_invariance_independent_family_triangular_decomposition_3 h hG g s (Equiv.refl _)]
  have key := unit_matrix_preserves_product h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (finset_sum_congr_modular_pair_constructions fun α _ => ?_).trans (key.trans (finset_sum_congr_modular_pair_constructions fun α _ => ?_))
  · rw [hfr α]; simp only [lift_to_zmod_p_pow, binary_form_sum]; simp [def_height_bounds_and_constructions_3, hπ α]
  · simp [def_height_bounds_and_constructions_3]; congr

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : modular_function_space W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}

include h hG

theorem equals_probabilistic_independence_bounds_3 {g : transfer_structure_congruence p j} {s} (ha : sc_good_map_lattice g s d term_index_type) : select_good_mf G term_index_type d = modify_mf_on_subset G g s d := by
  rw [select_good_mf, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact conditional_lift_independence.equivalence_invariance h hG ha
    (Exists.choose_spec (p := fun log2_color_count : transfer_structure_congruence p j × Finset ℕ => sc_good_map_lattice log2_color_count.1 log2_color_count.2 d term_index_type) ⟨(g, s), ha⟩)

end entropy_decomposition_determinant.probabilistic_independence_bounds
