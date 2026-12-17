module

public import Proofs.teichmuller_witt_vector
public import Proofs.finprod_independent_family

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence (independent_family_independent_family_triangular_decomposition finite_sum_congruence_scaled_grid_lattice_3 independent_family_measure_property)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition (map)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence.independent_family_independent_family_triangular_decomposition
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (surjective_add_hom_is_measurable unit_matrix_row_operation_closure indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
open _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.conditional_lift_independence

def scaled_y0 (G : divisibility_structure W j) (c : Prop) [Decidable c] : divisibility_structure W (j + 1) :=
  fun L => if c then lift_one_plus G L else G.up (j + 1) L

theorem product_expansion_via_conditional_lift (G : divisibility_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) :
    modify_mf_on_subset G g s d = span_of_finset_pairwise (Finset.range d) fun l => scaled_y0 G (l ∈ s) (lift_to_zmod_p_pow (apply_group_element_at_index g l)) := rfl

theorem conditional_lift_true_eq_keep (G : divisibility_structure W j) {c : Prop} [Decidable c] (hc : c) : scaled_y0 G c = lift_one_plus G :=
  funext fun _ => by simp [scaled_y0, hc]

theorem conditional_lift_false_eq_up (G : divisibility_structure W j) {c : Prop} [Decidable c] (hc : ¬c) : scaled_y0 G c = G.up (j + 1) :=
  funext fun _ => by simp [scaled_y0, hc]

theorem composed_map_independence (g : transfer_structure_congruence p j) (l : ℕ) : proper_analytic_action_data (lift_to_zmod_p_pow (apply_group_element_at_index g l)) := nonzero_implies_independent (endo_coeff_nonzero g l)

theorem independence_of_family_from_finset (g : transfer_structure_congruence p j) (s : Finset ℕ) : mutually_independent fun i : s => lift_to_zmod_p_pow (apply_group_element_at_index g i) :=
  (indep_pi_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_3 g (Function.Embedding.subtype (· ∈ s)))).2

theorem independence_of_finite_family {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → saturation_set → Γ}
    (hE : proper_analytic_action_data fun ω α => E α ω) : mutually_independent fun i : (Finset.univ : Finset σ) => E i := by
  obtain ⟨hloc, hpr⟩ := (indep_pi_iff.1 hE).2
  refine ⟨fun i => hloc i, fun c => ?_⟩
  convert hpr fun α => c ⟨α, Finset.mem_univ α⟩ using 1
  · congr 1; funext ω
    exact propext ⟨fun hc α => hc ⟨α, Finset.mem_univ α⟩, fun hc i => hc i⟩
  · exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv Finset.mem_univ) _ _ fun _ => rfl

theorem equidistributed_pair_iff {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ]
    {E : σ → saturation_set → Γ} (hE : proper_analytic_action_data fun ω α => E α ω) {a b : σ} (hab : a ≠ b) :
    proper_analytic_action_data (pair_height_add (E a) (E b)) :=
  hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom _ b))
    fun ⟨u, v⟩ => ⟨Function.update (fun _ => v) a u, by simp [Function.update_of_ne hab.symm]⟩)

theorem linear_update_preserves_property {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → saturation_set → Γ}
    (hE : proper_analytic_action_data fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    proper_analytic_action_data fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  let F : (σ → Γ) → (σ → Γ) := fun v => Function.update v a (φ v)
  have hF : Function.Injective F := fun v w hvw => by
    have kernel_nonzero : ∀ i, i ≠ a → v i = w i := fun i hi => by
      simpa [F, Function.update_of_ne hi] using congrFun hvw i
    funext i
    by_cases hi : i = a
    · subst hi; exact hφ v w kernel_nonzero (by simpa [F] using congrFun hvw i)
    · exact kernel_nonzero i hi
  convert hE.comp (equiv_is_measurable (Equiv.ofBijective F (Finite.injective_iff_bijective.1 hF)))
    using 2 with ω
  funext α; by_cases hα : α = a <;> simp [F, hα]

private theorem box_invariance_under_linear_shift {Γ : Type} [Fintype Γ] [CommRing Γ] {x y : (saturation_set → Γ) → W.M.F} (hxy : Le x y)
    {L L' : saturation_set → Γ} (hL : proper_analytic_action_data (pair_height_add L L')) (k : ℕ) :
    normed_smul_metric_space.box (x fun ω => L ω + k * L' ω) (y L') = normed_smul_metric_space.box (x L) (y L') := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hu : proper_analytic_action_data (pair_height_add (fun ω => L ω + k * L' ω) L') := hL.comp (equiv_is_measurable
      (⟨fun v : Γ × Γ => (v.1 + k * v.2, v.2), fun v : Γ × Γ => (v.1 - k * v.2, v.2),
        fun v => by simp, fun v => by simp⟩ : Γ × Γ ≃ Γ × Γ))
    rw [← ih, ← hxy _ _ hu]
    congr 2; funext ω; push_cast; ring

theorem linear_combination_map_finsum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q)
    (a : σ → ℕ →₀ ZMod q) :
    four_point_cayley_matrix q ι (∑ β, c β • a β) = linear_combination_of_evaluations c fun β => four_point_cayley_matrix q ι (a β) := by
  funext ω
  simp only [four_point_cayley_matrix, linear_combination_of_evaluations]
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by ring)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [mul_assoc]

theorem update_row_commutes {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R)
    (E : σ → saturation_set → R) (a : σ) (r : σ → R) :
    (fun α => linear_combination_of_evaluations (M.updateRow a r α) E) = Function.update (fun α => linear_combination_of_evaluations (M α) E) a (linear_combination_of_evaluations r E) := by
  funext α; by_cases hα : α = a <;> simp [hα]

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : saturation_set → ZMod (p ^ (j + 1))}

include h hG

theorem satisfies_property_independent_family_triangular_decomposition : eqv_and_measurable_structure (scaled_y0 G c) :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.transform_G_has_property h else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).1

theorem unit_scaling_invariant (β : (ZMod (p ^ (j + 1)))ˣ) (hL : proper_analytic_action_data L) :
    scaled_y0 G c (fun ω => β * L ω) = scaled_y0 G c L :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.gauss_sum_unit_mul_invariance h β hL
  else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).2.2.2.1 β L hL

theorem monotone_in_c_independent_family_triangular_decomposition_3 (hc : c → c') : Le (scaled_y0 G c) (scaled_y0 G c') := by
  by_cases h1 : c
  · rw [conditional_lift_true_eq_keep G h1, conditional_lift_true_eq_keep G (hc h1)]; exact hG.gauss_sum_le_self h
  · rw [conditional_lift_false_eq_up G h1]
    by_cases h2 : c'
    · rw [conditional_lift_true_eq_keep G h2]; exact hG.up_le_lift_one_plus
    · rw [conditional_lift_false_eq_up G h2]; exact (hG.G_up_properties h (Nat.le_succ j)).2.1

theorem le_W_x : Le (scaled_y0 G c) (gamma_condition W) :=
  if hc : c then conditional_lift_true_eq_keep G hc ▸ hG.gauss_sum_le_W_bound h else conditional_lift_false_eq_up G hc ▸ (hG.G_up_properties h (Nat.le_succ j)).2.2.1

theorem add_pL_invariance (hL : proper_analytic_action_data (pair_height_add L L')) :
    scaled_y0 G c (fun ω => L ω + p * L' ω) ⊞₂ scaled_y0 G c' L' = scaled_y0 G c L ⊞₂ scaled_y0 G c' L' := by
  by_cases hc : c
  · by_cases hd : c'
    · exact box_invariance_under_linear_shift (monotone_in_c_independent_family_triangular_decomposition_3 h hG (fun _ => hd)) hL p
    · rw [conditional_lift_true_eq_keep G hc, conditional_lift_false_eq_up G hd]; exact hG.gauss_sum_shift_by_p h hL
  · exact box_invariance_under_linear_shift (monotone_in_c_independent_family_triangular_decomposition_3 h hG (fun e => absurd e hc)) hL p

theorem properties_conjunction (hL : proper_analytic_action_data L) : is_nonpositive_on_special_set (scaled_y0 G c L) ∧ stabilizer_of_coloring L (scaled_y0 G c L) :=
  ⟨(satisfies_property_independent_family_triangular_decomposition h hG).valid_implies_well_formed L hL, fun g hg => by rw [(satisfies_property_independent_family_triangular_decomposition h hG).eqv g L hL, hg]⟩

theorem row_update_preserves_product {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data fun ω α => E α ω) {a b : σ} (hab : a ≠ b)
    (m : ZMod (p ^ (j + 1)))
    (e : scaled_y0 G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ scaled_y0 G (b ∈ s) (E b) =
      scaled_y0 G (a ∈ s) (E a) ⊞₂ scaled_y0 G (b ∈ s) (E b))
    {E' : σ → saturation_set → ZMod (p ^ (j + 1))}
    (h_k_exists_3 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    proper_analytic_action_data (fun ω α => E' α ω) ∧
      span_of_finset_pairwise Finset.univ (fun α => scaled_y0 G (α ∈ s) (E' α)) =
        span_of_finset_pairwise Finset.univ fun α => scaled_y0 G (α ∈ s) (E α) := by
  have hU : proper_analytic_action_data (fun ω α => E' α ω) := h_k_exists_3 ▸ linear_update_preserves_property hE a (fun v => v a + m * v b)
    fun v w kernel_nonzero hvw => add_right_cancel (kernel_nonzero b hab.symm ▸ hvw)
  refine ⟨hU, ?_⟩
  have fl : ∀ {F : σ → saturation_set → _}, (proper_analytic_action_data fun ω α => F α ω) →
      independent_family_independent_family_triangular_decomposition Finset.univ fun α => scaled_y0 G (α ∈ s) (F α) := fun hF =>
    independent_family_measure_property (independence_of_finite_family hF) fun i _ => properties_conjunction h hG ((indep_pi_iff.1 hF).1 i)
  rw [(fl hU).finprod_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (fl hE).finprod_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab]
  subst h_k_exists_3
  simp only [Function.update_self, Function.update_of_ne hab.symm]
  rw [e]; congr 1
  exact finite_sum_congruence_scaled_grid_lattice_3 fun i hi => by simp at hi; simp [Function.update_of_ne hi.2]

theorem unit_matrix_preserves_product {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    {E : σ → saturation_set → ZMod (p ^ (j + 1))} (hE : proper_analytic_action_data fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, distribution_concentration_property p 0 (M a b) = 0) :
    span_of_finset_pairwise Finset.univ (fun α => scaled_y0 G (α ∈ s) (linear_combination_of_evaluations (M α) E)) =
      span_of_finset_pairwise Finset.univ fun α => scaled_y0 G (α ∈ s) (E α) := by
  have linear_map_additive : ∀ a b, linear_combination_of_evaluations (a + b) E = fun ω => linear_combination_of_evaluations a E ω + linear_combination_of_evaluations b E ω :=
    fun a b => funext fun ω => by simp [linear_combination_of_evaluations, add_mul, Finset.sum_add_distrib]
  have eval_smul_scalar : ∀ t (a : σ → _), linear_combination_of_evaluations (t • a) E = fun ω => t * linear_combination_of_evaluations a E ω :=
    fun t a => funext fun ω => by simp [linear_combination_of_evaluations, Finset.mul_sum, mul_assoc]
  have pre : ∀ (g : Matrix σ σ _) l r (φ : (σ → _) → _)
      (hφ : ∀ v w, (∀ i ≠ l, v i = w i) → φ v = φ w → v l = w l)
      (hw : ∀ ω, φ (fun β => linear_combination_of_evaluations (g.updateRow l r β) E ω) = linear_combination_of_evaluations (g l) E ω),
      (proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g.updateRow l r α) E ω) → proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω := by
    intro g l r φ hφ hw hn
    convert linear_update_preserves_property hn l φ hφ using 2 with ω
    funext α; by_cases hα : α = l <;> simp [hα, hw, Matrix.updateRow_ne]
  have conjunction_of_hyp : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (M α) E ω := by
    convert hE.comp (equiv_is_measurable (Matrix.toLinearEquiv' M hM.invertible).toEquiv) using 1
    rfl
  refine unit_matrix_row_operation_closure s (fun g => (proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω) →
      span_of_finset_pairwise Finset.univ (fun α => scaled_y0 G (α ∈ s) (linear_combination_of_evaluations (g α) E)) =
        span_of_finset_pairwise Finset.univ fun α => scaled_y0 G (α ∈ s) (E α))
    (fun _ => finite_sum_congruence_scaled_grid_lattice_3 fun α _ => by
      rw [show linear_combination_of_evaluations ((1 : Matrix σ σ _) α) E = E α from
        funext fun ω => by simp [linear_combination_of_evaluations, Matrix.one_apply]])
    ?_ ?_ ?_ M hM hs conjunction_of_hyp
  · intro g l β ih hn
    have hp : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω :=
      pre g l _ (fun v => ↑β⁻¹ * v l)
        (fun v w _ hvw => (Units.mul_right_inj β⁻¹).1 hvw) (fun ω => by simp [eval_smul_scalar]) hn
    rw [← ih hp]
    refine finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_
    by_cases hα : α = l
    · subst hα; rw [Matrix.updateRow_self, eval_smul_scalar]; exact unit_scaling_invariant h hG β ((indep_pi_iff.1 hp).1 α)
    · rw [Matrix.updateRow_ne hα]
  · intro g l l' hll' aeval_gen_zero ih hn
    have hp : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω :=
      pre g l _ (fun v => v l - v l') (fun v w boolean_component_weight hvw => sub_left_inj.1 (boolean_component_weight l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, linear_map_additive]) hn
    rw [← ih hp]
    refine (row_update_preserves_product h hG s hp hll' 1 ?_ ?_).2
    · have hle := monotone_in_c_independent_family_triangular_decomposition_3 h hG (G := G) (c := l ∈ s) (c' := l' ∈ s) (by tauto)
      simpa using hle _ _ (equidistributed_pair_iff hp hll')
    · funext α; by_cases hα : α = l <;> simp [hα, linear_map_additive, Matrix.updateRow_ne]
  · intro g l l' hll' ih hn
    have hp : proper_analytic_action_data fun ω α => linear_combination_of_evaluations (g α) E ω :=
      pre g l _ (fun v => v l - p * v l')
        (fun v w boolean_component_weight hvw => sub_left_inj.1 (boolean_component_weight l' hll'.symm ▸ hvw))
        (fun ω => by simp [Matrix.updateRow_ne hll'.symm, linear_map_additive, eval_smul_scalar]) hn
    rw [← ih hp]
    refine (row_update_preserves_product h hG s hp hll' p (add_pL_invariance h hG (equidistributed_pair_iff hp hll')) ?_).2
    funext α; by_cases hα : α = l <;> simp [hα, linear_map_additive, eval_smul_scalar, Matrix.updateRow_ne]

theorem of_composition_independent_family_triangular_decomposition (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    independent_family_independent_family_triangular_decomposition s fun l => scaled_y0 G (c l) (lift_to_zmod_p_pow (apply_group_element_at_index g l)) :=
  independent_family_measure_property (independence_of_family_from_finset g s) fun i _ => properties_conjunction h hG (composed_map_independence g i)

theorem permutation_invariance_independent_family_triangular_decomposition_3 (g : transfer_structure_congruence p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    modify_mf_on_subset G g s d = span_of_finset_pairwise Finset.univ fun α : Fin d => scaled_y0 G ((π α : ℕ) ∈ s) (lift_to_zmod_p_pow (apply_group_element_at_index g (π α))) := by
  have hfl : independent_family_independent_family_triangular_decomposition Finset.univ fun α : Fin d => scaled_y0 G ((α : ℕ) ∈ s) (lift_to_zmod_p_pow (apply_group_element_at_index g α)) :=
    independent_family_measure_property (independence_of_finite_family (independent_family_from_embedding_probabilistic_independence_bounds_3 g Fin.valEmbedding)) fun i _ => properties_conjunction h hG (composed_map_independence g i)
  have hr : Finset.range d = (Finset.univ : Finset (Fin d)).map Fin.valEmbedding := by ext; simp
  rw [product_expansion_via_conditional_lift, hr, independent_family_independent_family_triangular_decomposition.map _ (of_composition_independent_family_triangular_decomposition h hG g _ (· ∈ s))]
  have e := independent_family_independent_family_triangular_decomposition.map (s := Finset.univ)
    (u := fun α : Fin d => scaled_y0 G ((α : ℕ) ∈ s) (lift_to_zmod_p_pow (apply_group_element_at_index g α)))
    π.toEmbedding (by rw [Finset.map_univ_equiv]; exact hfl)
  rwa [Finset.map_univ_equiv] at e

theorem equivalence_invariance {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {d : ℕ} {cartan_matrix_condition : Submodule (ZMod p) (finsupp_zmod_p p)}
    (ha : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) (ha' : good_pair_condition_probabilistic_independence_bounds_4 g' s' d cartan_matrix_condition) : modify_mf_on_subset G g' s' d = modify_mf_on_subset G g s d := by
  obtain ⟨π, M, hM, hπ, hb, hfr⟩ := span_equality_invertible_matrix ha ha'
  have hU := independent_family_from_embedding_probabilistic_independence_bounds_3 g (Fin.valEmbedding (n := d))
  rw [permutation_invariance_independent_family_triangular_decomposition_3 h hG g' s' π, permutation_invariance_independent_family_triangular_decomposition_3 h hG g s (Equiv.refl _)]
  have key := unit_matrix_preserves_product h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) hU hM
    (fun a ha b hb' => hb a b (Finset.mem_filter.1 ha).2
      fun h' => hb' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))
  refine (finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_).trans (key.trans (finite_sum_congruence_scaled_grid_lattice_3 fun α _ => ?_))
  · rw [hfr α]; simp only [lift_to_zmod_p_pow, linear_combination_map_finsum]; simp [scaled_y0, hπ α]
  · simp [scaled_y0]; congr

end conditional_lift_independence

open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : valid_params_probabilistic_independence_bounds p η l) {G : divisibility_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {cartan_matrix_condition h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}

include h hG

theorem equals_probabilistic_independence_bounds_3 {g : transfer_structure_congruence p j} {s} (ha : good_pair_condition_probabilistic_independence_bounds_4 g s d cartan_matrix_condition) : select_good_mf G cartan_matrix_condition d = modify_mf_on_subset G g s d := by
  rw [select_good_mf, dite_cond_eq_true (eq_true ⟨(g, s), ha⟩)]
  exact conditional_lift_independence.equivalence_invariance h hG ha
    (Exists.choose_spec (p := fun log2_color_count : transfer_structure_congruence p j × Finset ℕ => good_pair_condition_probabilistic_independence_bounds_4 log2_color_count.1 log2_color_count.2 d cartan_matrix_condition) ⟨(g, s), ha⟩)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
