module

public import Proofs.height_sublattice_bounds
public import Proofs.realization_type_nonempty
public import Proofs.ultrafilter_exp_approximation
import Proofs.scalar_mult_bundle

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem positivity_entropy_decomposition_determinant (u ϑ : ℝ) : 0 < exp_approx_rational u ϑ :=
  approximate_embedding_pairing.exp_approx_rational_positive u ϑ
theorem log_approximation {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (exp_approx_rational u ϑ) - ϑ * u| ≤ Real.log 2 :=
  approximate_embedding_pairing.log_approx_bound hu ϑ
structure lattice_data (A : matroid_structure_entropy_decomposition_determinant_3) (σ : divergence_data) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.sub_module_closure_inductive (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))

namespace lattice_data
open matroid_structure_entropy_decomposition_determinant_3 approximate_embedding_pairing
variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data}

def Le (l' l : lattice_data A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (l'.t J - l.t J * g J) ⊥

private theorem card_fin_m_fintype (l : lattice_data A σ) : approximate_embedding_pairing.cubic_dominated_by_u_approximate_embedding_pairing σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [approximate_embedding_pairing.cubic_dominated_by_u_approximate_embedding_pairing] using l.rank
private abbrev closure_transfer_across_spans (l : lattice_data A σ) : multiplicative_submultiplicative A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.card_fin_m_fintype⟩
private theorem le_iff_t {l' l : lattice_data A σ} : Le l' l ↔ approximate_embedding 0 l'.closure_transfer_across_spans l'.t l.closure_transfer_across_spans l.t := by
  refine exists_congr fun g => and_congr (by simp [subexponential_matrix]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_comap_iff]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, matrix_vec_mul_sub, action_composition_group_action_height_bounds_2] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_bot_iff_x, matrix_vec_mul_sub, action_composition_group_action_height_bounds_2, (h x hx).2]⟩⟩
private theorem exists_t (l : lattice_data A σ) : ∃ c, subexponential_matrix σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, pointwise_exp_implies_growth_bound h⟩
theorem Le.identity_2 (l : lattice_data A σ) : Le l l :=
  le_iff_t.2 (.identity_2 _ _)
theorem Le.trans {l₁ l₂ l₃ : lattice_data A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  le_iff_t.2 ((le_iff_t.1 h).trans (le_iff_t.1 h'))
instance : Preorder (lattice_data A σ) where
  le := Le
  le_refl := Le.identity_2
  le_trans _ _ _ := Le.trans

theorem norm_bound_via_submatrix_reindex {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      matrix_bounded_by_entropy_decomposition_determinant ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ left_kernel_of_one_minus_eps _ _ => left_kernel_of_one_minus_eps _ _⟩
def of_exists_and_bound {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.sub_module_closure_inductive (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))) : lattice_data A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => perm_2 (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => good_closed_under_matrix_map _ (word J), rank,
        norm_bound_via_submatrix_reindex norm⟩

theorem unit_card_cubed_bounded (σ : divergence_data) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, u_dominates_constant σ _ one_pos⟩
theorem identity_matrix_norm_bound (σ : divergence_data) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def sub_2 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) : lattice_data A σ :=
  of_exists_and_bound (ι := fun _ => Unit) S (fun _ => 1) h (unit_card_cubed_bounded σ) (identity_matrix_norm_bound σ)
def o : lattice_data A σ := sub_2 (fun _ => ⊤) fun _ => top_submodule_is_good

theorem scaled_matrix_norm_bound (ϑ : ℝ) (l : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (exp_approx_rational (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, subexponential_matrix.smul (theta_exponential_bound σ ϑ) (pointwise_exp_implies_growth_bound h) 1 one_pos⟩
def coprimality_of_Z_up (ϑ : ℝ) (l : lattice_data A σ) : lattice_data A σ :=
  ⟨l.m, l.S, fun J => exp_approx_rational (σ.u J) ϑ • l.t J, l.word, l.rank, scaled_matrix_norm_bound ϑ l⟩
def map_submodule_by_linear (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (l : lattice_data A σ) : lattice_data A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => is_unit_submodule_map _ (l.word J),
      l.rank, l.norm⟩
def is_below_scaled_zero (l : lattice_data A σ) : Prop := ∃ φ, coprimality_of_Z_up (-φ) o ≤ l

private theorem shifted_ladder_pairing_one (φ : ℝ) :
    approximate_embedding 0 (coprimality_of_Z_up (-φ) (o : lattice_data A σ)).closure_transfer_across_spans (coprimality_of_Z_up (-φ) o).t (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) :=
  .approximation_cong_intro (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, by
    simp only [coprimality_of_Z_up, o, sub_2, of_exists_and_bound]; erw [matrix_vec_mul_smul, matrix_vec_mul_submatrix, gl_rep_one, weighted_sum_diagonal_matrix]; rfl⟩
private theorem shifted_ladder_pairing_two (φ : ℝ) :
    approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) (coprimality_of_Z_up (-φ) (o : lattice_data A σ)).closure_transfer_across_spans (coprimality_of_Z_up (-φ) o).t :=
  .approximation_cong_intro (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_top_submodule_lattice_operations_2 _, matrix_selection_composition _ (equivalence_permutation_matrix ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [coprimality_of_Z_up, o, sub_2, of_exists_and_bound]; erw [weighted_sum_diagonal_matrix, matrix_vec_mul_smul, matrix_vec_mul_submatrix, gl_rep_one]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def direct_sum_subspace (ρ : Type) [Fintype ρ] (l : κ → lattice_data A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  finsum_is_O_of_each_is_O (⨅ i, ((l i).S J).preimage_2 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrix_from_lattice_and_int (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (exp_approx_rational (σ.u J) (-φ) • 1)
variable (d : entropy_structure A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) : ℝ :=
  Fintype.card ρ * φ + ultrafilter_limit_ennreal σ.𝒰 fun J => d.entropy_adjusted_by_matrix (direct_sum_subspace ρ l J) (matrix_from_lattice_and_int φ v l J) / σ.u J
theorem direct_sum_subspace_is_word (l : κ → lattice_data A σ) (J : ℕ) : A.sub_module_closure_inductive (direct_sum_subspace ρ l J) :=
  good_closed_under_sum_type (filter_map_iInf fun i => good_closed_under_matrix_preimage _ ((l i).word J)) top_submodule_is_good
private abbrev distance_sequence (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) : ℕ → ℝ :=
  atom_2 d (product_top_component ρ fun i => (l i).closure_transfer_across_spans) (holds_for_small_eta φ v fun i => (l i).t)
private theorem degree_evaluation_formula (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) (J : ℕ) :
    d.entropy_adjusted_by_matrix (direct_sum_subspace ρ l J) (matrix_from_lattice_and_int φ v l J) = distance_sequence d φ v l J := by
  unfold distance_sequence atom_2 direct_sum_subspace matrix_from_lattice_and_int holds_for_small_eta height_bind_le growth_from_cols pair_map_from_product
  congr!
  congr 1; ext a p; simp [ite_choice]
private theorem degree_over_u_converges (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    Tendsto (fun J => distance_sequence d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (exists_t (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [degree_evaluation_formula]
  exact tendsto_ratio_ultrafilter_limit d (zero_relation_top_to_pi φ v) (zero_distance_composed_matrix v (fun i => (exists_t (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem rank_le_dimension {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → lattice_data A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → lattice_data A σ} (h : approximate_embedding a (product_top_component ρ fun i => (l' i).closure_transfer_across_spans) (holds_for_small_eta φ' v' fun
        i => (l' i).t)
      (product_top_component ρ fun i => (l i).closure_transfer_across_spans) (holds_for_small_eta φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.le_of_pointwise_limit d (pi_object_satisfies_property φ' v') (degree_over_u_converges d φ' v' l') (degree_over_u_converges d φ v l)
  linarith
theorem normalized_distance_converges (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (direct_sum_subspace ρ l J) (matrix_from_lattice_and_int φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [degree_evaluation_formula] using degree_over_u_converges d φ v l
theorem rank_invariant_under_group_action (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    r d φ v (fun i => map_submodule_by_linear g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.group_action_invariance_height_and_prime_bounds (g J) (direct_sum_subspace_is_word l J)]
  congr 1
  simp only [direct_sum_subspace, map_submodule_by_linear, finsum_is_O_of_each_is_O, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_quotient_map, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_top_hom_submodule_lattice_action_3]
  rw [← Finset.inf_univ_eq_iInf, matroid_structure_entropy_decomposition_determinant_4.Hom.hom_map_finset_inf_hom_submodule_lattice_action_3]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).reindex_t_app _ _).symm)
end Family

theorem m_times_w_over_u_tends_to_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * entropy_bound_m (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  squeeze_equiv (f := fun _ => 0) (fun ε hε => (eventually_t_le_lam_le_J σ).mono fun J left_kernel_of_one_minus_eps =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg_something _)) (mul_pos hε left_kernel_of_one_minus_eps).le) (cubic_dominated_by_u_approximate_embedding_pairing.subadditive_naturals_bound
        h) (by simp)
private theorem shift_pairing_self (ϑ : ℝ) (l : lattice_data A σ) : approximate_embedding ϑ (coprimality_of_Z_up ϑ l).closure_transfer_across_spans (coprimality_of_Z_up ϑ l).t l.closure_transfer_across_spans l.t :=
  .approximation_cong_scalar (theta_exponential_bound σ ϑ) fun _ => rfl
private theorem neg_shift_preserves_pair (ϑ : ℝ) (l : lattice_data A σ) : approximate_embedding (-ϑ) l.closure_transfer_across_spans l.t (coprimality_of_Z_up ϑ l).closure_transfer_across_spans (coprimality_of_Z_up ϑ l).t :=
  .approximation_cong_scalar (neg_theta_exponential_bound σ ϑ) fun _ => (inv_smul_smul₀ (exp_approx_rational_positive _ _).ne' _).symm
variable (d : entropy_structure A)
theorem weight_support_monotone (ϑ : ℝ) : Monotone (coprimality_of_Z_up ϑ : lattice_data A σ → lattice_data A σ) :=
  fun _ _ h => le_iff_t.2 ((le_iff_t.1 h).smul fun J => exp_approx_rational (σ.u J) ϑ)
theorem shift_subadditive_bounds (ϑ threshold_val : ℝ) (l : lattice_data A σ) : coprimality_of_Z_up threshold_val (coprimality_of_Z_up ϑ l) ≤ coprimality_of_Z_up (ϑ + threshold_val) l ∧ coprimality_of_Z_up (ϑ + threshold_val) l ≤ coprimality_of_Z_up threshold_val
    (coprimality_of_Z_up ϑ l) :=
  ⟨le_iff_t.2 ((((shift_pairing_self threshold_val _).trans' (shift_pairing_self ϑ l)).trans' (neg_shift_preserves_pair _ l)).mono (by linarith)),
    le_iff_t.2 ((((shift_pairing_self _ l).trans' (neg_shift_preserves_pair ϑ l)).trans' (neg_shift_preserves_pair threshold_val _)).mono (by linarith))⟩
theorem projection_zero_index (l : lattice_data A σ) : coprimality_of_Z_up 0 l ≤ l :=
  le_iff_t.2 (shift_pairing_self 0 l)
theorem nonneg_shift_ge_identity (ϑ : ℝ) (h : 0 ≤ ϑ) (l : lattice_data A σ) : l ≤ coprimality_of_Z_up ϑ l :=
  le_iff_t.2 ((neg_shift_preserves_pair ϑ l).mono (by linarith))
private theorem rank_zero_when_thresholds_negative {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → lattice_data A σ}
    (h : ∀ i, subexponential_matrix σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (zero_relation_top_to_pi φ v).le_of_pointwise_limit d (top_construction_is_full φ) (top_construction_limit d φ)
      (degree_over_u_converges d φ v l)
  have h2 := (zero_distance_composed_matrix v h (neg_neg φ).le).le_of_pointwise_limit d (pi_object_satisfies_property φ v) (degree_over_u_converges d φ v l)
    (top_construction_limit d _)
  linarith
theorem eval_empty_index_matrix (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    lattice_data A σ) :
    r d φ v l = 0 :=
  rank_zero_when_thresholds_negative d v isEmptyElim
theorem rank_additive_in_parameter (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        coprimality_of_Z_up (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := coproduct_distance_pair (X := fun i => (Sum.elim l (fun _ => coprimality_of_Z_up (-φ) o) i).closure_transfer_across_spans)
    (t := fun i => (Sum.elim l (fun _ => coprimality_of_Z_up (-φ) o) i).t) h v (fun _ => shifted_ladder_pairing_one φ) fun _ =>
        shifted_ladder_pairing_two φ
  linarith [rank_le_dimension d (l := l) h1, rank_le_dimension d (l' := l) h2]
theorem eval_label_shift_invariance (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    lattice_data A σ) :
    r d (φ - ϑ) v (fun i => coprimality_of_Z_up ϑ (l i)) = r d φ v l := by
  linarith [rank_le_dimension d (l := l)
    (sub_one_le_o_pow (fun i => ((shift_pairing_self ϑ (l i)).pair_map_from_product (v · i)).trans
      (zero_relation_fiber_to_pi (X := fun i => (l i).closure_transfer_across_spans) (t := fun i => (l i).t) φ v i))
      (((relation_shift_difference φ (φ - ϑ)).mono (by linarith)).trans (zero_relation_top_to_pi φ v))),
    rank_le_dimension d (l' := l)
    (sub_one_le_o_pow (fun i => ((neg_shift_preserves_pair ϑ (l i)).pair_map_from_product (v · i)).trans
      (zero_relation_fiber_to_pi (X := fun i => (coprimality_of_Z_up ϑ (l i)).closure_transfer_across_spans) (t := fun i => (coprimality_of_Z_up ϑ (l i)).t) (φ - ϑ) v i))
      (((relation_shift_difference (φ - ϑ) φ).mono (by linarith)).trans (zero_relation_top_to_pi (φ - ϑ) v)))]
theorem rank_block_diagonal_additive (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → lattice_data A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → multiplicative_submultiplicative A σ) s J, Matrix.fromCols (height_bind_le (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [height_bind_le, growth_from_cols, pair_map_from_product]
  have e : ∀ J, distance_sequence d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      distance_sequence d φ v l J + distance_sequence d φ v' l' J := fun J => by
    unfold distance_sequence; rw [block_matrix_decomposition_approximate_embedding_pairing_3]; simp only [z]
    exact d.height_block_diagonal_additive_height_and_prime_bounds (multiplicative_submultiplicative.word _ J) (multiplicative_submultiplicative.word _ J) _ _
  have := tendsto_nhds_unique (degree_over_u_converges d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((degree_over_u_converges d φ v l).add (degree_over_u_converges d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem rank_matrix_product_bound (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → lattice_data A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using rank_le_dimension d (distance_matrix_product v q (fun i i' hq => le_iff_t.1 (h i i' hq)) (sub_self φ).le)
theorem eval_block_matrix_superadditivity (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → lattice_data A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (block_matrix_dominance d (X := product_top_component ρ fun i => (l i).closure_transfer_across_spans) (X' := product_top_component ρ' fun i => (l' i).closure_transfer_across_spans)
    (fun J => Matrix.fromCols (height_bind_le w (fun i => (l' i).t) J) 0) (pi_object_satisfies_property φ v) (pi_object_satisfies_property φ
        v')).le_of_pointwise_limit
    (((degree_over_u_converges d φ v l).add (degree_over_u_converges d φ v' l')).congr fun J => by rw [add_div])
    ((degree_over_u_converges d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold distance_sequence; rw [block_matrix_decomposition_approximate_embedding_pairing_3]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem rank_unimodular_transform_bound {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (invariant_under_unimodular_transform d φ hp det v).le_of_pointwise_limit (degree_over_u_converges d φ (p * v) l)
      (degree_over_u_converges d φ v l)
  linarith
theorem eval_left_multiply_inequality (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := eval_block_matrix_superadditivity d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := rank_matrix_product_bound d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := rank_unimodular_transform_bound d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, rank_block_diagonal_additive, eval_empty_index_matrix] at t m e
  linarith
theorem tendsto_at_bot_zero (l : lattice_data A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := exists_t l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (rank_zero_when_thresholds_negative d _ fun _ => hc.mono (by linarith)).symm)
def filtration_matroid (σ : divergence_data) : rank_function_structure_entropy_decomposition_determinant_2 (lattice_data A σ) where
  o := o
  sh := coprimality_of_Z_up
  weight_support_monotone := weight_support_monotone
  shift_subadditive_bounds := shift_subadditive_bounds
  projection_zero_index := projection_zero_index
  nonneg_shift_ge_identity := nonneg_shift_ge_identity
  r φ := fun v l => r d φ v l
  eval_empty_index_matrix := eval_empty_index_matrix d
  rank_additive_in_parameter := rank_additive_in_parameter d
  eval_label_shift_invariance := eval_label_shift_invariance d
  rank_block_diagonal_additive := rank_block_diagonal_additive d
  rank_matrix_product_bound := rank_matrix_product_bound d
  eval_left_multiply_inequality := eval_left_multiply_inequality d
  eval_block_matrix_superadditivity := eval_block_matrix_superadditivity d
  tendsto_at_bot_zero := tendsto_at_bot_zero d

variable {d} (R : (filtration_matroid d σ).Real)
theorem pi_group_action_lift : ∃ a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), ∀ g l, a.app g (R.U l) = R.U (map_submodule_by_linear g l) := by
  exact R.pi_group_action_lift map_submodule_by_linear (fun l => .of_eq (by cases l; simp [map_submodule_by_linear, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [map_submodule_by_linear, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [map_submodule_by_linear, o, sub_2, of_exists_and_bound]; congr 1; funext J
      exact ((A.act.hom (g J)).eval_map_commutes_group_action_estimates _ _).trans (congrArg _ (A.act.hom (g J)).hom_map_top_hom_submodule_lattice_action_3)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => rank_invariant_under_group_action d g φ
private theorem is_below_scaled_zero.exists_phi_bound_for_l {l : lattice_data A σ} (h : l.is_below_scaled_zero) :
    ∃ φ, coprimality_of_Z_up (-φ) o ≤ l ∧ approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) l.closure_transfer_across_spans l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (shifted_ladder_pairing_two φ).trans (le_iff_t.1 hφ)⟩
theorem is_below_scaled_zero.eventually_map_eq_top {l : lattice_data A σ} (h : l.is_below_scaled_zero) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.exists_phi_bound_for_l; h.int_valuation (top_construction_is_full _)
theorem is_below_scaled_zero.U {l : lattice_data A σ} (h : l.is_below_scaled_zero) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.nat_poly_bound_growth_bound_predicates φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.nat_poly_bound_growth_bound_predicates (-φ) R.C.o) ∧
    Tendsto (fun J => d.entropy_adjusted_by_matrix (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toadmissible_lattice_structure_entropy_decomposition_determinant_3.atom_2 (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.exists_phi_bound_for_l
  obtain ⟨c, hc⟩ := exists_t l
  have shift_label_eq_2 : ∀ ϑ l, R.U (coprimality_of_Z_up ϑ l) = R.C.nat_poly_bound_growth_bound_predicates (-ϑ) (R.U l) := R.shift_power_identity
  have uo : R.U o = R.C.o := R.h_shift_eq
  have om : R.C.o ∈ R.C.L Unit := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id R.C.o ▸ R.C.o_in_C_unit Unit
  have lo : R.C.nat_poly_bound_growth_bound_predicates φ R.C.o ≤ R.U l := by simpa [shift_label_eq_2, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.nat_poly_bound_growth_bound_predicates (-c) R.C.o := by
    simpa [shift_label_eq_2, uo] using R.mono (le_iff_t.2 ((subexponential_matrix.relation_zero_from_condition (X := l.closure_transfer_across_spans) hc).trans
        (shifted_ladder_pairing_two (-c))))
  have sp : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image, matroid_structure_entropy_decomposition_determinant_4.Sub.vec_single_of_vanishing]
    convert matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self (R.U l); ext ⟨⟩ ⟨⟩; simp
  have complex_sign_to_zmod2 : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at complex_sign_to_zmod2
  rw [show R.C.holds_for_small_eta φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id])] at complex_sign_to_zmod2
  refine ⟨(ring_like_structure_on_relation.le_iff_rel_pow_ne_infinity (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (ring_like_structure_on_relation.eval_of_le_member_in_le φ om)).2 (R.C.todistance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ lo)),
    ⟨max φ c, (ring_like_structure_on_relation.antitone_in_time (le_max_left _ _) (R.C.pointwise_bound _ om)).trans lo,
    hi.trans (ring_like_structure_on_relation.antitone_in_time (neg_le_neg (le_max_right _ _)) (R.C.pointwise_bound _ om))⟩, ?_⟩
  rw [complex_sign_to_zmod2]
  exact squeeze_equiv ((sub_one_le_o_pow (fun _ => approximate_embedding.of_equality fun J => by ext ⟨⟩; simp [pair_map_from_product])
      hb).zero_shift_dominance d
    (pi_object_satisfies_property φ (fun _ _ : Unit => (1 : ℤ)))) (((approximate_embedding.of_equality fun J => by ext ⟨⟩; simp [pair_map_from_product]).trans
      (zero_relation_fiber_to_pi (X := fun _ : Unit => l.closure_transfer_across_spans) (t := fun _ => l.t) φ (fun _ _ => 1) ())).zero_shift_dominance d
        (hb.int_valuation (top_construction_is_full φ))) (degree_over_u_converges d φ _ fun _ => l)
end lattice_data
end entropy_decomposition_determinant
