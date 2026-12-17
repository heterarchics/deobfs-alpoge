module

public import Proofs.submodule_height_bounds
public import Proofs.matroid_realization
public import Proofs.exp_approx_divergence
import Proofs.valuation_shift_approximation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

theorem exp_approx_rational_is_positive (u ϑ : ℝ) : 0 < exp_approx_rational u ϑ := approximate_embedding_pairing.exp_approx_rational_positive u ϑ
theorem log_approximation_bound {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (exp_approx_rational u ϑ) - ϑ * u| ≤ Real.log 2 :=
  approximate_embedding_pairing.log_exp_approx_close hu ϑ

structure lattice_data (A : adelic_structure) (σ : divergence_data) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.sub_module_closure_inductive (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))

namespace lattice_data
open adelic_structure approximate_embedding_pairing
variable {A : adelic_structure} {σ : divergence_data}

def Le (l' l : lattice_data A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (l'.t J - l.t J * g J) ⊥

private theorem card_is_finite (l : lattice_data A σ) : approximate_embedding_pairing.cubic_dominated σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa only [Fintype.card_fin, approximate_embedding_pairing.cubic_dominated] using l.rank
private abbrev to_subspace_family (l : lattice_data A σ) : multiplicative_submultiplicative A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.card_is_finite⟩
private theorem le_iff_matrix_condition {l' l : lattice_data A σ} : Le l' l ↔ approximate_embedding 0 l'.to_subspace_family l'.t l.to_subspace_family l.t := by
  refine exists_congr fun g => and_congr (by simp only [subexponential_matrix, zero_add]) (eventually_congr (.of_forall fun J => ?_))
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap]
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_le_iff_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_comap, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_submodule_bot_iff, matrix_toLin_sub_apply, mulVec_mul_assoc, sub_eq_zero]
  exact ⟨fun h x hx => ⟨h.1 x hx, h.2 x hx⟩, fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩⟩
private theorem matrix_norm_bound_lattice_data_construction (l : lattice_data A σ) : ∃ c, subexponential_matrix σ c l.t := l.norm.imp fun _ => hasSubexpMatrix_of_entrywise_bound

theorem Le.Le_refl (l : lattice_data A σ) : Le l l := le_iff_matrix_condition.2 (.Le_refl _ _)
theorem Le.trans {l₁ l₂ l₃ : lattice_data A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  le_iff_matrix_condition.2 ((le_iff_matrix_condition.1 h).trans (le_iff_matrix_condition.1 h'))
instance : Preorder (lattice_data A σ) where
  le := Le
  le_refl := Le.Le_refl
  le_trans _ _ _ := Le.trans

theorem norm_bound_submatrix_transfer {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      matrix_bounded_by_entropy_decomposition_determinant ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  h.imp fun _ hc => hc.mono fun _ left_kernel_of_one_minus_eps k _ => left_kernel_of_one_minus_eps k _
def of_fintype_sum {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.sub_module_closure_inductive (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), matrix_bounded_by_entropy_decomposition_determinant (t J) (Real.exp (c * σ.u J))) : lattice_data A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => bounded_equiv (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => vanishing_map_forward _ (word J), rank, norm_bound_submatrix_transfer norm⟩

theorem unit_rank_bound (σ : divergence_data) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J := const_cubic_dominated_approximate_embedding_pairing_2 σ _
theorem unit_matrix_norm_bound (σ : divergence_data) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) := ⟨0, .of_forall fun _ _ _ => by simp⟩
def sub_2 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.sub_module_closure_inductive (S J)) : lattice_data A σ :=
  of_fintype_sum (ι := fun _ => Unit) S (fun _ => 1) h (unit_rank_bound σ) (unit_matrix_norm_bound σ)
def o : lattice_data A σ := sub_2 (fun _ => ⊤) fun _ => top_vanishing

theorem scalar_mul_norm_bound (ϑ : ℝ) (l : lattice_data A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    matrix_bounded_by_entropy_decomposition_determinant (exp_approx_rational (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨_, h⟩ := l.matrix_norm_bound_lattice_data_construction
  ⟨_, h.smul (hasSubexpConstant_exp σ ϑ) 1 one_pos⟩
def shift_label (ϑ : ℝ) (l : lattice_data A σ) : lattice_data A σ :=
  ⟨l.m, l.S, fun J => exp_approx_rational (σ.u J) ϑ • l.t J, l.word, l.rank, scalar_mul_norm_bound ϑ l⟩
def map_scalar_mult (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (l : lattice_data A σ) : lattice_data A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => act_preserves _ (l.word J), l.rank, l.norm⟩
def is_below_scaled_zero (l : lattice_data A σ) : Prop := ∃ φ, shift_label (-φ) o ≤ l

private theorem scaled_zero_le_top (φ : ℝ) :
    approximate_embedding 0 (shift_label (-φ) (o : lattice_data A σ)).to_subspace_family (shift_label (-φ) o).t (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) :=
  .approximate_embedding_of_map (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all _, by
    rw [scalar_matrix_pairing]
    exact (matrix_toLin_smul_apply _ _ x).trans (congrArg _ ((matrix_toLin_submatrix _ _ _ x).trans (mulVec_one_x _)))⟩
private theorem top_le_scaled_zero (φ : ℝ) :
    approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) (shift_label (-φ) (o : lattice_data A σ)).to_subspace_family (shift_label (-φ) o).t :=
  .approximate_embedding_of_map (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, matroid_structure_entropy_decomposition_determinant_2.Sub.top_sub_contains_all _, matrix_vecMul_of_selection_matrix (R := ℚ) (Fintype.equivFin Unit).symm _
      (fun k => ite_eq_left (Equiv.apply_symm_apply _ k)) (fun _ _ h => (h rfl).elim) x⟩, by
      rw [scalar_matrix_pairing]
      refine ((matrix_toLin_smul_apply _ _ _).trans (congrArg _ ((matrix_toLin_submatrix _ _ _ _).trans ?_))).symm
      exact mulVec_one_x (R := ℚ) x⟩

section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def pi_submodule_of_family (ρ : Type) [Fintype ρ] (l : κ → lattice_data A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m J)) ⊕ ρ) :=
  sub_equiv_congr (⨅ i, ((l i).S J).reindex_T fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def matrix_from_lattice_and_int (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (exp_approx_rational (σ.u J) (-φ) • 1)
variable (d : entropy_structure A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) : ℝ :=
  Fintype.card ρ * φ + ultrafilter_limit_ennreal σ.𝒰 fun J => d.entropy_adjusted_by_matrix (pi_submodule_of_family ρ l J) (matrix_from_lattice_and_int φ v l J) / σ.u J
theorem submodule_is_valid (l : κ → lattice_data A σ) (J : ℕ) : A.sub_module_closure_inductive (pi_submodule_of_family ρ l J) :=
  vanishing_product (generic_iInf fun i => vanishing_map_backward _ ((l i).word J)) top_vanishing

private abbrev distance_sequence (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) : ℕ → ℝ :=
  atom_2 d (product_top_component ρ fun i => (l i).to_subspace_family) (shift_join φ v fun i => (l i).t)
private theorem distance_equals_abbrev (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) (J : ℕ) :
    d.entropy_adjusted_by_matrix (pi_submodule_of_family ρ l J) (matrix_from_lattice_and_int φ v l J) = distance_sequence d φ v l J := by
  have : pi_submodule_of_family ρ l J = (product_top_component ρ fun i => (l i).to_subspace_family).S J := by
    refine congrArg (sub_equiv_congr · ⊤) (iInf_congr fun i => congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T · _) ?_)
    ext a p
    simp [if_then_pick]
  rw [this]
  rfl
private theorem distance_tends_to_rank_minus_card_phi (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    Tendsto (fun J => distance_sequence d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  choose c hc using fun i => (l i).matrix_norm_bound_lattice_data_construction
  obtain ⟨C, hC⟩ := Finite.bddAbove_range c
  simp only [r, add_sub_cancel_left, distance_equals_abbrev]
  exact tendsto_ratio_from_relations d (product_approximates_top_rho φ v) (bounded_shift_gives_negative_c_approx (c := max C (-φ)) v
    (fun i => (hc i).mono ((hC ⟨i, rfl⟩).trans (le_max_left _ _))) (neg_le.1 (le_max_right _ _)))
private theorem rank_monotonicity_bound_lattice_data_construction {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → lattice_data A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → lattice_data A σ} (h : approximate_embedding a (product_top_component ρ fun i => (l' i).to_subspace_family) (shift_join φ' v' fun i => (l' i).t)
      (product_top_component ρ fun i => (l i).to_subspace_family) (shift_join φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  linarith [h.almost_leq_limit d (product_satisfies_approximate_embedding_pairing φ' v') (distance_tends_to_rank_minus_card_phi d φ' v' l') (distance_tends_to_rank_minus_card_phi d φ v l)]

theorem normalized_distance_converges (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    Tendsto (fun J => d.entropy_adjusted_by_matrix (pi_submodule_of_family ρ l J) (matrix_from_lattice_and_int φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [distance_equals_abbrev] using distance_tends_to_rank_minus_card_phi d φ v l
theorem rank_invariant_under_transform (g : ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    r d φ v (fun i => map_scalar_mult g (l i)) = r d φ v l := by
  have sub : ∀ J, pi_submodule_of_family ρ (fun i => map_scalar_mult g (l i)) J = (A.act.hom (g J)).app _ (pi_submodule_of_family ρ l J) := fun J => by
    rw [pi_submodule_of_family, pi_submodule_of_family, matroid_structure_entropy_decomposition_determinant_2.Hom.BaseChange_app, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_map_top_hom_submodule_lattice_action_2, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
    refine congrArg (sub_equiv_congr · ⊤) (((A.act.hom (g J)).hom_map_finset_inf_hom_submodule_lattice_action_2 _ _).trans ?_).symm
    exact Finset.inf_congr rfl fun i _ => (A.act.hom (g J)).reindex_t_app _ _
  refine congrArg (_ + ultrafilter_limit_ennreal σ.𝒰 ·) (funext fun J => congrArg (· / _) ?_)
  rw [sub]
  exact d.d_invariant_under_group_action (g J) (submodule_is_valid l J) _
end Family

theorem over_u_tends_to_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * entropy_bound_m (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine equiv_tendsto_same_limit (f := fun _ => 0) (fun ε hε => ?_) (cubic_dominated.cubic_dominated_mul_subexponential_tendsto_zero h) (by simp)
  filter_upwards [divergence_data_dominates_constant σ 0 hε] with J left_kernel_of_one_minus_eps using add_nonneg (mul_nonneg (Nat.cast_nonneg _) (nonneg_entropy_decomposition_determinant_3 _)) left_kernel_of_one_minus_eps

private theorem shift_preserves_relation_forward (ϑ : ℝ) (l : lattice_data A σ) : approximate_embedding ϑ (shift_label ϑ l).to_subspace_family (shift_label ϑ l).t l.to_subspace_family l.t :=
  .approx_scalar_family (X := l.to_subspace_family) (hasSubexpConstant_exp σ ϑ) fun _ => rfl
private theorem shift_preserves_relation_backward (ϑ : ℝ) (l : lattice_data A σ) : approximate_embedding (-ϑ) l.to_subspace_family l.t (shift_label ϑ l).to_subspace_family (shift_label ϑ l).t :=
  .approx_scalar_family (X := l.to_subspace_family) (hasSubexpConstant_inv_exp σ ϑ) fun _ => (inv_smul_smul₀ (exp_approx_rational_is_positive _ _).ne' _).symm

variable (d : entropy_structure A)
theorem shift_is_monotone_lattice_data_construction_2 (ϑ : ℝ) : Monotone (shift_label ϑ : lattice_data A σ → lattice_data A σ) :=
  fun _ _ h => le_iff_matrix_condition.2 ((le_iff_matrix_condition.1 h).smul _)
theorem shift_additive_bounds (ϑ threshold_val : ℝ) (l : lattice_data A σ) : shift_label threshold_val (shift_label ϑ l) ≤ shift_label (ϑ + threshold_val) l ∧ shift_label (ϑ + threshold_val) l ≤ shift_label threshold_val (shift_label ϑ l) :=
  ⟨le_iff_matrix_condition.2 ((((shift_preserves_relation_forward threshold_val _).trans' (shift_preserves_relation_forward ϑ l)).trans' (shift_preserves_relation_backward (ϑ + threshold_val) l)).mono (by linarith)),
    le_iff_matrix_condition.2 ((((shift_preserves_relation_forward (ϑ + threshold_val) l).trans' (shift_preserves_relation_backward ϑ l)).trans' (shift_preserves_relation_backward threshold_val _)).mono (by linarith))⟩
theorem zero_shift_leq_id (l : lattice_data A σ) : shift_label 0 l ≤ l := le_iff_matrix_condition.2 (shift_preserves_relation_forward 0 l)
theorem nonneg_shift_geq_id (ϑ : ℝ) (h : 0 ≤ ϑ) (l : lattice_data A σ) : l ≤ shift_label ϑ l := le_iff_matrix_condition.2 ((shift_preserves_relation_backward ϑ l).mono (neg_nonpos.2 h))

private theorem rank_zero_when_target_negative {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ → lattice_data A σ}
    (h : ∀ i, subexponential_matrix σ (-φ) (l i).t) : r d φ v l = 0 := by
  have lim := distance_tends_to_rank_minus_card_phi d φ v l
  have h₁ := (product_approximates_top_rho φ v).almost_leq_limit d (top_filtration_is_full φ) (tendsto_scaled_ratio_limit d φ) lim
  have h₂ := (bounded_shift_gives_negative_c_approx (X := fun i => (l i).to_subspace_family) v h (neg_neg φ).le).almost_leq_limit d (product_satisfies_approximate_embedding_pairing φ v) lim
    (tendsto_scaled_ratio_limit d _)
  linarith
theorem empty_index_sum_is_zero (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    r d φ v l = 0 := rank_zero_when_target_negative d v isEmptyElim
theorem rank_column_extension_formula (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => shift_label (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h₁, h₂⟩ := bidirectional_product_approximation (X := fun i => (Sum.elim l (fun _ => shift_label (-φ) o) i).to_subspace_family)
    (t := fun i => (Sum.elim l (fun _ => shift_label (-φ) o) i).t) h v (fun _ => scaled_zero_le_top φ) fun _ => top_le_scaled_zero φ
  linarith [rank_monotonicity_bound_lattice_data_construction d (l := l) h₁, rank_monotonicity_bound_lattice_data_construction d (l' := l) h₂]
theorem shift_labels_preserves_sum (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ) :
    r d (φ - ϑ) v (fun i => shift_label ϑ (l i)) = r d φ v l := by
  classical
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → i = i' :=
    fun h => by_contra fun ne => h (Matrix.one_apply_ne ne)
  have h₁ := rank_monotonicity_bound_lattice_data_construction d (l := l) (l' := fun i => shift_label ϑ (l i)) (matrix_composition_approximation (a := ϑ) (φ := φ) (φ' := φ - ϑ) v 1
    (fun i i' h => by obtain rfl := diag h; exact shift_preserves_relation_forward ϑ (l i)) (by linarith))
  have h₂ := rank_monotonicity_bound_lattice_data_construction d (l := fun i => shift_label ϑ (l i)) (l' := l) (matrix_composition_approximation (a := -ϑ) (φ := φ - ϑ) (φ' := φ) v 1
    (fun i i' h => by obtain rfl := diag h; exact shift_preserves_relation_backward ϑ (l i)) (by linarith))
  rw [Matrix.mul_one] at h₁ h₂
  linarith
theorem block_diagonal_sum_additive (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → lattice_data A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have add : ∀ J, distance_sequence d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J = distance_sequence d φ v l J + distance_sequence d φ v' l' J := by
    intro J
    refine (block_matrix_decomposition_approximate_embedding_pairing_2 d _ φ v 0 v' J).trans (.trans (congrArg (d.entropy_adjusted_by_matrix _) ?_)
      (d.d_block_diagonal_additive (multiplicative_submultiplicative.word _ J) (multiplicative_submultiplicative.word _ J) _ _))
    refine congrArg (Matrix.fromBlocks _ · 0 _) ?_
    ext j (p | k)
    exacts [mul_eq_zero_of_left Int.cast_zero _, rfl]
  have lim := distance_tends_to_rank_minus_card_phi d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l')
  simp only [add, add_div, Fintype.card_sum, Nat.cast_add] at lim
  linarith [tendsto_nhds_unique lim ((distance_tends_to_rank_minus_card_phi d φ v l).add (distance_tends_to_rank_minus_card_phi d φ v' l'))]
theorem rank_matrix_product_inequality (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ) (l : κ → lattice_data A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → lattice_data A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using rank_monotonicity_bound_lattice_data_construction d (matrix_composition_approximation (φ := φ) (φ' := φ) v q (fun i i' hq => le_iff_matrix_condition.1 (h i i' hq)) (sub_self φ).le)
theorem block_matrix_sum_geq_blocks (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → lattice_data A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have triangular_map : almost_leq σ (fun J => distance_sequence d φ v l J + distance_sequence d φ v' l' J)
      (distance_sequence d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')) := by
    rw [distance_sequence, distance_sequence, distance_sequence, funext (block_matrix_decomposition_approximate_embedding_pairing_2 d _ φ v w v')]
    exact additive_distance_full d _ (product_satisfies_approximate_embedding_pairing φ v) (product_satisfies_approximate_embedding_pairing φ v')
  have := triangular_map.almost_leq_limit (by simpa only [add_div] using (distance_tends_to_rank_minus_card_phi d φ v l).add (distance_tends_to_rank_minus_card_phi d φ v' l'))
    (distance_tends_to_rank_minus_card_phi d φ _ _)
  rw [Fintype.card_sum, Nat.cast_add] at this
  linarith
theorem left_multiply_sum_leq_original (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ)
    (l : κ → lattice_data A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  let none : Empty → lattice_data A σ := Empty.elim
  have diag : ∀ {i i' : κ}, (1 : Matrix κ κ ℤ) i i' ≠ 0 → l i' ≤ l i :=
    fun h => (by_contra fun ne => h (Matrix.one_apply_ne ne) : _ = _) ▸ le_rfl
  have h₁ := block_matrix_sum_geq_blocks d φ (0 : Matrix ρ Empty ℤ) none v (p * v) l
  have h₂ := rank_matrix_product_inequality d φ (Matrix.fromRows v (p * v)) l (Matrix.fromCols (0 : Matrix κ Empty ℤ) 1) (Sum.elim none l)
    (by rintro i (⟨⟨⟩⟩ | i') h; exact diag h)
  have h₃ := (det_one_matrix_action_invariance d φ (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp) (Matrix.fromRows v 0)).almost_leq_limit
    (distance_tends_to_rank_minus_card_phi d φ _ l) (distance_tends_to_rank_minus_card_phi d φ _ l)
  have h₄ := rank_matrix_product_inequality d φ (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l none)
    (Matrix.fromRows 1 (0 : Matrix Empty κ ℤ)) l (by rintro (i | ⟨⟨⟩⟩) i' h; exact diag h)
  have h₅ := block_diagonal_sum_additive d φ v l (0 : Matrix ρ' Empty ℤ) none
  rw [empty_index_sum_is_zero d φ _ none] at h₁ h₅
  simp only [Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_mul_fromRows, Matrix.mul_zero, Matrix.mul_one,
    Matrix.one_mul, add_zero] at h₂ h₃ h₄
  linarith
theorem rank_tends_to_zero_at_bot (l : lattice_data A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) := by
  obtain ⟨c, hc⟩ := l.matrix_norm_bound_lattice_data_construction
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (-c)] with φ hφ using (rank_zero_when_target_negative d _ fun _ => hc.mono (le_neg.1 hφ)).symm

def filtration_matroid (σ : divergence_data) : rank_function_structure_entropy_decomposition_determinant_2 (lattice_data A σ) where
  o := o
  sh := shift_label
  shift_is_monotone_lattice_data_construction_2 := shift_is_monotone_lattice_data_construction_2
  shift_additive_bounds := shift_additive_bounds
  zero_shift_leq_id := zero_shift_leq_id
  nonneg_shift_geq_id := nonneg_shift_geq_id
  r φ := fun v l => r d φ v l
  empty_index_sum_is_zero := empty_index_sum_is_zero d
  rank_column_extension_formula := rank_column_extension_formula d
  shift_labels_preserves_sum := shift_labels_preserves_sum d
  block_diagonal_sum_additive := block_diagonal_sum_additive d
  rank_matrix_product_inequality := rank_matrix_product_inequality d
  left_multiply_sum_leq_original := left_multiply_sum_leq_original d
  block_matrix_sum_geq_blocks := block_matrix_sum_geq_blocks d
  rank_tends_to_zero_at_bot := rank_tends_to_zero_at_bot d

variable {d} (R : (filtration_matroid d σ).Real)
theorem exists_action_lift : ∃ a : R.C.group_action_on_matroid (ℕ → exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant), ∀ g l, a.app g (R.U l) = R.U (map_scalar_mult g l) := by
  refine R.exists_action_lift map_scalar_mult (fun l => .of_eq ?_) (fun g h l => .of_eq ?_) (fun g => .of_eq ?_) (fun _ _ _ => .rfl)
    fun g φ => rank_invariant_under_transform d g φ
  · simp only [map_scalar_mult, Pi.one_apply, A.act.one]
  · simp only [map_scalar_mult, Pi.mul_apply, A.act.mul]
    rfl
  · simp only [filtration_matroid, map_scalar_mult, o, sub_2, of_fintype_sum]
    congr
    exact funext fun J => ((A.act.hom (g J)).graded_component_homomorphism_compat _ _).trans (congrArg _ (A.act.hom (g J)).hom_map_top_hom_submodule_lattice_action_2)
private theorem is_below_scaled_zero.exists_phi_bounding_l {l : lattice_data A σ} (h : l.is_below_scaled_zero) :
    ∃ φ, shift_label (-φ) o ≤ l ∧ approximate_embedding 0 (multiplicative_submultiplicative.top A σ Unit) (scalar_matrix σ Unit φ) l.to_subspace_family l.t :=
  h.imp fun φ hφ => ⟨hφ, (top_le_scaled_zero φ).trans (le_iff_matrix_condition.1 hφ)⟩
theorem is_below_scaled_zero.eventually_full_submodule {l : lattice_data A σ} (h : l.is_below_scaled_zero) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨φ, _, hφ⟩ := h.exists_phi_bounding_l
  hφ.int_valuation (top_filtration_is_full φ)
theorem is_below_scaled_zero.U {l : lattice_data A σ} (h : l.is_below_scaled_zero) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.power_2 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.power_2 (-φ) R.C.o) ∧
    Tendsto (fun J => d.entropy_adjusted_by_matrix (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.tonorm_structure_entropy_decomposition_determinant.atom_2 (R.U l))) := by
  obtain ⟨φ, hφ, floor⟩ := h.exists_phi_bounding_l
  obtain ⟨c, hc⟩ := l.matrix_norm_bound_lattice_data_construction
  have h_c_unit_mem : R.C.o ∈ R.C.C Unit := R.h_shift_eq ▸ R.mem _
  have h_shift_label_eq : ∀ ψ, R.U (shift_label (-ψ) o) = R.C.power_2 ψ R.C.o := fun ψ => by
    rw [← R.h_shift_eq]
    exact (R.shift_power_identity (-ψ) o).trans (by rw [neg_neg]; rfl)
  have low : R.C.power_2 φ R.C.o ≤ R.U l := h_shift_label_eq φ ▸ R.mono hφ
  have high : R.U l ≤ R.C.power_2 (-c) R.C.o :=
    h_shift_label_eq (-c) ▸ R.mono (le_iff_matrix_condition.2 ((hc.zero_shift_relation_consequence (X := l.to_subspace_family)).trans (top_le_scaled_zero (-c))))
  have shifted_subobject_as_shift : R.C.shift_join φ (R.U l) = R.U l := by rwa [ring_like_structure_on_relation.shift_join, ring_like_structure_on_relation.sub_pow_unit_eq_id, sup_eq_left]
  refine ⟨shifted_subobject_as_shift ▸ R.C.sup_power_mem φ _ (R.mem l), ⟨max φ c, (ring_like_structure_on_relation.shift_antitone_in_t (le_max_left _ _) h_c_unit_mem).trans low,
    high.trans (ring_like_structure_on_relation.shift_antitone_in_t (neg_le_neg (le_max_right _ _)) h_c_unit_mem)⟩, ?_⟩
  let v : Matrix Unit Unit ℤ := 1
  have span : matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image v (fun _ => R.U l) = R.U l := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.matrix_image, Finset.univ_unique, Finset.sup_singleton]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one (R.U l)
  have one : ∀ J, rel_prod_x (X := l.to_subspace_family) (v · ()) l.t J = l.t J := fun J => by
    ext
    simp [rel_prod_x, v]
  have up := (approximate_embedding.approx_eq_gamma fun J => (one J).symm).trans
    (component_approximates_product (X := fun _ => l.to_subspace_family) (t := fun _ => l.t) φ v ())
  have down := sub_one_le_o_pow (X := fun _ => l.to_subspace_family) (t := fun _ => l.t) (v := v) (fun _ => .approx_eq_gamma one) floor
  rw [← shifted_subobject_as_shift, ← span, R.value]
  exact equiv_tendsto_same_limit (down.zero_error_same_limit d (product_satisfies_approximate_embedding_pairing φ v)) (up.zero_error_same_limit d (floor.int_valuation (top_filtration_is_full φ)))
    (distance_tends_to_rank_minus_card_phi d φ v fun _ => l)

end lattice_data
end entropy_decomposition_determinant
