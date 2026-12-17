module

public import Proofs.teichmuller_lift_reduction
public import Proofs.independent_family_span

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ}

namespace conditional_lift_independence
def frame_point_map (G : reduction_structure_residue_map_module_structure W j) (c : Prop) [Decidable c] : reduction_structure_residue_map_module_structure W (j + 1) := fun L => if c then lift_one_plus G L else G.up (j + 1) L
theorem ghost_map_product_decomposition (G : reduction_structure_residue_map_module_structure W j) (g : transfer_structure_congruence p j) (s : Finset ℕ) (d : ℕ) :
    selective_lift G g s d = box_finset_sum (Finset.range d) fun l => frame_point_map G (l ∈ s) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) := rfl
theorem conditional_lift_true_case (G : reduction_structure_residue_map_module_structure W j) {c : Prop} [Decidable c] (hc : c) : frame_point_map G c = lift_one_plus G := funext fun _ => ite_eq_left hc
theorem conditional_lift_false_case (G : reduction_structure_residue_map_module_structure W j) {c : Prop} [Decidable c] (hc : ¬c) : frame_point_map G c = G.up (j + 1) :=
  funext fun _ => ite_eq_right hc

theorem ghost_component_is_unit_or_zero (g : transfer_structure_congruence p j) (l : ℕ) : uniform_random_variable (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) := nonzero_a_gives_independent (eval_coeff_nonzero g l)
theorem finite_product_ghost_components (g : transfer_structure_congruence p j) (s : Finset ℕ) : mutually_independent fun i : s => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g i) :=
  (indep_pi_family_iff.1 (independent_family_from_embedding_probabilistic_independence_bounds_2 g (Function.Embedding.subtype (· ∈ s)))).2
theorem finite_index_family_property {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) : mutually_independent fun i : (Finset.univ : Finset σ) => E i :=
  (indep_pi_family_iff.1 (hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.arrowCongr (Equiv.subtypeUnivEquiv Finset.mem_univ).symm
    (Equiv.refl Γ))))).2
theorem pair_independent {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] [AddCommGroup Γ] {E : σ → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) {a b : σ} (hab : a ≠ b) : uniform_random_variable (shifted_pair (E a) (E b)) :=
  hE.comp (surj_hom_preserves_independence ((Pi.evalAddMonoidHom (fun _ => Γ) a).prod (Pi.evalAddMonoidHom (fun _ => Γ) b))
    fun x => ⟨Function.update (fun _ => x.2) a x.1, by simp [hab.symm]⟩)
theorem linear_combination_preserves_property_cone_pairing_decomposition {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ] {E : σ → product_finite_type → Γ}
    (hE : uniform_random_variable fun ω α => E α ω) (a : σ) (φ : (σ → Γ) → Γ)
    (hφ : ∀ v w, (∀ i ≠ a, v i = w i) → φ v = φ w → v a = w a) :
    uniform_random_variable fun ω α => Function.update E a (fun ω => φ fun β => E β ω) α ω := by
  have inj : Function.Injective fun v : σ → Γ => Function.update v a (φ v) := fun v w e => by
    have off : ∀ i ≠ a, v i = w i := fun i hi => by simpa [hi] using congrFun e i
    funext i
    rcases eq_or_ne i a with rfl | hi
    exacts [hφ v w off (by simpa using congrFun e i), off i hi]
  convert hE.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))) using 3 with ω α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

theorem eval_poly_finset_sum {q : ℕ} (ι : ℕ ↪ ℕ) {σ : Type} [Fintype σ] (c : σ → ZMod q) (a : σ → ℕ →₀ ZMod q) :
    submodule_x q ι (∑ β, c β • a β) = linear_map_preserves_reduction c fun β => submodule_x q ι (a β) := by
  classical
  funext ω
  rw [linear_map_preserves_reduction]
  induction (Finset.univ : Finset σ) using Finset.induction_on with
  | empty => simp [submodule_x]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, eval_poly_add_gl2_transform_polynomials, vandermonde_smul_C, ← ih]
theorem matrix_row_update_dot_product {R σ : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (M : Matrix σ σ R) (E : σ → product_finite_type → R)
    (a : σ) (r : σ → R) :
    (fun α => linear_map_preserves_reduction (M.updateRow a r α) E) = Function.update (fun α => linear_map_preserves_reduction (M α) E) a (linear_map_preserves_reduction r E) := by
  funext α
  rcases eq_or_ne α a with rfl | hα
  · simp
  · simp [hα]

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L L' : product_finite_type → ZMod (p ^ (j + 1))}
include h hG
theorem is_independent_family_triangular_decomposition : eqv_and_measurable_structure (frame_point_map G c) := by
  by_cases hc : c
  exacts [conditional_lift_true_case G hc ▸ hG.lifted_G_satisfies_condition h, conditional_lift_false_case G hc ▸ (hG.G_up_n_properties h j.le_succ).1]
theorem unit_scalar_invariant (β : (ZMod (p ^ (j + 1)))ˣ) (hL : uniform_random_variable L) : frame_point_map G c (fun ω => β * L ω) = frame_point_map G c L := by
  by_cases hc : c
  exacts [conditional_lift_true_case G hc ▸ hG.f_eval_valuation_eq_one h β hL, conditional_lift_false_case G hc ▸ (hG.G_up_n_properties h j.le_succ).2.2.2.1 β L hL]
theorem height_le_degree_of_vanishing (hc : c → c') : Le (frame_point_map G c) (frame_point_map G c') := by
  by_cases h₁ : c
  · rw [conditional_lift_true_case G h₁, conditional_lift_true_case G (hc h₁)]
    exact hG.lifted_G_le_itself h
  by_cases h₂ : c'
  · rw [conditional_lift_false_case G h₁, conditional_lift_true_case G h₂]
    exact hG.up_le_lift_one_plus
  · rw [conditional_lift_false_case G h₁, conditional_lift_false_case G h₂]
    exact (hG.G_up_n_properties h j.le_succ).2.1
theorem le_independent_family_triangular_decomposition : Le (frame_point_map G c) (kernel_quotient_path_construction W) := by
  by_cases hc : c
  exacts [conditional_lift_true_case G hc ▸ hG.lifted_G_le_W h, conditional_lift_false_case G hc ▸ (hG.G_up_n_properties h j.le_succ).2.2.1]
theorem additive_congruence (hL : uniform_random_variable (shifted_pair L L')) :
    frame_point_map G c (fun ω => L ω + p * L' ω) ⊞₂ frame_point_map G c' L' = frame_point_map G c L ⊞₂ frame_point_map G c' L' := by
  by_cases hc : c → c'
  · simpa only [nsmul_eq_mul] using (height_le_degree_of_vanishing h hG hc).le_integer_shift (is_independent_family_triangular_decomposition h hG).eqv (is_independent_family_triangular_decomposition h hG).eqv p hL
  · rw [conditional_lift_true_case G (Classical.not_imp.1 hc).1, conditional_lift_false_case G (Classical.not_imp.1 hc).2]
    exact hG.lifted_G_additive_shift h hL
theorem satisfies_and (hL : uniform_random_variable L) : is_nonpositive_on_special_set (frame_point_map G c L) ∧ stabilizer_of_fixed_point L (frame_point_map G c L) := ⟨(is_independent_family_triangular_decomposition h hG).phi_satisfies_property L hL, (is_independent_family_triangular_decomposition h hG).eqv.holds_operator_norm_indicator_properties hL⟩

theorem row_update_preserves_entropy_profile {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable fun ω α => E α ω) {a b : σ} (hab : a ≠ b) (m : ZMod (p ^ (j + 1)))
    (e : frame_point_map G (a ∈ s) (fun ω => E a ω + m * E b ω) ⊞₂ frame_point_map G (b ∈ s) (E b) = frame_point_map G (a ∈ s) (E a) ⊞₂ frame_point_map G (b ∈ s) (E b))
    {E' : σ → product_finite_type → ZMod (p ^ (j + 1))} (h_k_exists_2 : E' = Function.update E a fun ω => E a ω + m * E b ω) :
    uniform_random_variable (fun ω α => E' α ω) ∧
      box_finset_sum Finset.univ (fun α => frame_point_map G (α ∈ s) (E' α)) = box_finset_sum Finset.univ fun α => frame_point_map G (α ∈ s) (E α) := by
  have u : uniform_random_variable fun ω α => E' α ω :=
    h_k_exists_2 ▸ linear_combination_preserves_property_cone_pairing_decomposition hE a (fun v => v a + m * v b) fun v w off e => by simpa [off b hab.symm] using e
  have flat : ∀ {E : σ → product_finite_type → ZMod (p ^ (j + 1))}, uniform_random_variable (fun ω α => E α ω) →
      independent_family_independent_family_triangular_decomposition Finset.univ fun α => frame_point_map G (α ∈ s) (E α) := fun hE =>
    pi_conjugate_pair_of_members (finite_index_family_property hE) fun α _ => satisfies_and h hG ((indep_pi_family_iff.1 hE).1 α)
  refine ⟨u, ?_⟩
  rw [(flat u).independent_family_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab,
    (flat hE).independent_family_erase_two (Finset.mem_univ a) (Finset.mem_univ b) hab, h_k_exists_2, Function.update_self,
    Function.update_of_ne hab.symm, e]
  refine congrArg _ (finsum_congr_probabilistic_independence_bounds fun α hα => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hα))]

theorem invertible_matrix_preserves_entropy_profile {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) {E : σ → product_finite_type → ZMod (p ^ (j + 1))}
    (hE : uniform_random_variable fun ω α => E α ω) {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M)
    (hs : ∀ a ∈ s, ∀ b ∉ s, zmod_digit_extraction p 0 (M a b) = 0) :
    box_finset_sum Finset.univ (fun α => frame_point_map G (α ∈ s) (linear_map_preserves_reduction (M α) E)) = box_finset_sum Finset.univ fun α => frame_point_map G (α ∈ s) (E α) := by
  refine (unit_matrix_property_propagation s (fun M => uniform_random_variable (fun ω α => linear_map_preserves_reduction (M α) E ω) ∧
    box_finset_sum Finset.univ (fun α => frame_point_map G (α ∈ s) (linear_map_preserves_reduction (M α) E)) = box_finset_sum Finset.univ fun α => frame_point_map G (α ∈ s) (E α))
    ?_ ?_ ?_ ?_ M hM hs).2
  · have one : ∀ α, linear_map_preserves_reduction ((1 : Matrix σ σ (ZMod (p ^ (j + 1)))) α) E = E α := fun α => by
      funext ω
      simp [linear_map_preserves_reduction, Matrix.one_apply]
    simpa only [one] using ⟨hE, trivial⟩
  · rintro M a β ⟨u, e⟩
    have row : linear_map_preserves_reduction ((β : ZMod (p ^ (j + 1))) • M a) E = fun ω => β * linear_map_preserves_reduction (M a) E ω := by
      funext ω
      simp [linear_map_preserves_reduction, Finset.mul_sum, mul_assoc]
    have injective_update := matrix_row_update_dot_product M E a ((β : ZMod (p ^ (j + 1))) • M a)
    rw [row] at injective_update
    refine ⟨?_, Eq.trans (finsum_congr_probabilistic_independence_bounds fun α _ => ?_) e⟩
    · simpa only [← injective_update] using linear_combination_preserves_property_cone_pairing_decomposition u a (fun v => β * v a) fun v w _ e => by simpa using e
    · rw [congrFun injective_update α]
      rcases eq_or_ne α a with rfl | hα
      · rw [Function.update_self, unit_scalar_invariant h hG β ((indep_pi_family_iff.1 u).1 α)]
      · rw [Function.update_of_ne hα]
  · rintro M a b hab hs ⟨u, e⟩
    have := row_update_preserves_entropy_profile h hG s u hab 1 (by simpa only [one_mul] using height_le_degree_of_vanishing h hG (by tauto) _ _ (pair_independent u hab))
      ((matrix_row_update_dot_product M E a (M a + M b)).trans (congrArg _ (by
        funext ω
        simp [linear_map_preserves_reduction, add_mul, Finset.sum_add_distrib])))
    exact ⟨this.1, this.2.trans e⟩
  · rintro M a b hab ⟨u, e⟩
    have := row_update_preserves_entropy_profile h hG s u hab p (additive_congruence h hG (pair_independent u hab))
      ((matrix_row_update_dot_product M E a (M a + (p : ZMod (p ^ (j + 1))) • M b)).trans (congrArg _ (by
        funext ω
        simp [linear_map_preserves_reduction, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])))
    exact ⟨this.1, this.2.trans e⟩

theorem of_g_and_s (g : transfer_structure_congruence p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] :
    independent_family_independent_family_triangular_decomposition s fun l => frame_point_map G (c l) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) :=
  pi_conjugate_pair_of_members (Z := fun l => lift_to_zmod_p_pow (derivation_wronskian_property_transfer g l)) (finite_product_ghost_components g s) fun l _ => satisfies_and h hG (ghost_component_is_unit_or_zero g l)

theorem permutation_invariance_independent_family_triangular_decomposition_2 (g : transfer_structure_congruence p j) (s : Finset ℕ) {d : ℕ} (π : Equiv.Perm (Fin d)) :
    selective_lift G g s d = box_finset_sum Finset.univ fun α : Fin d => frame_point_map G ((π α : ℕ) ∈ s) (lift_to_zmod_p_pow (derivation_wronskian_property_transfer g (π α))) := by
  have e : Finset.univ.map (π.toEmbedding.trans Fin.valEmbedding) = Finset.range d := by
    rw [← Finset.map_map, Finset.map_univ_equiv, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [ghost_map_product_decomposition, ← e]
  exact independent_family_independent_family_triangular_decomposition.map _ (of_g_and_s h hG g _ _)

theorem dependent_on_submodule_only {g g' : transfer_structure_congruence p j} {s s' : Finset ℕ} {d : ℕ} {term_index_type : Submodule (ZMod p) (finsupp_zmod_p p)}
    (ha : sc_good_map_lattice g s d term_index_type) (ha' : sc_good_map_lattice g' s' d term_index_type) : selective_lift G g' s' d = selective_lift G g s d := by
  obtain ⟨π, M, hM, hπ, hs, row⟩ := equiv_between_generators ha ha'
  have := invertible_matrix_preserves_entropy_profile h hG (Finset.univ.filter fun α : Fin d => (α : ℕ) ∈ s) (independent_family_from_embedding_probabilistic_independence_bounds_2 g Fin.valEmbedding) hM
    fun a ha b hb => hs a b (by simpa using ha) (by simpa using hb)
  rw [permutation_invariance_independent_family_triangular_decomposition_2 h hG g' s' π, permutation_invariance_independent_family_triangular_decomposition_2 h hG g s 1]
  refine (finsum_congr_probabilistic_independence_bounds fun α _ => ?_).trans (this.trans (finsum_congr_probabilistic_independence_bounds fun α _ => ?_))
  · simp only [frame_point_map, hπ, row, lift_to_zmod_p_pow, eval_poly_finset_sum, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply]
  · exact if_congr (by simp) rfl rfl
end conditional_lift_independence
open conditional_lift_independence

variable [W.IsDense] {D : dense_data_structure W} {η l : ℝ} (h : sieve_parameter_conditions p η l) {G : reduction_structure_residue_map_module_structure W j} (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
  {term_index_type h_cartan_matrix : Submodule (ZMod p) (finsupp_zmod_p p)} {d : ℕ}
include h hG
theorem equals_probabilistic_independence_bounds_2 {g : transfer_structure_congruence p j} {s} (ha : sc_good_map_lattice g s d term_index_type) : choose_good_lift G term_index_type d = selective_lift G g s d := by
  have ex : ∃ log2_color_count : transfer_structure_congruence p j × Finset ℕ, sc_good_map_lattice log2_color_count.1 log2_color_count.2 d term_index_type := ⟨(g, s), ha⟩
  rw [choose_good_lift, dite_eq_left ex]
  exact dependent_on_submodule_only h hG ha ex.choose_spec

end entropy_decomposition_determinant.probabilistic_independence_bounds
