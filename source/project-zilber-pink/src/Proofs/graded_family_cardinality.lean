module

public import Proofs.ultrafilter_exp_approximation
public import Proofs.empty_module_7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open matroid_structure_entropy_decomposition_determinant_3 matroid_structure_entropy_decomposition_determinant_4.Sub Matrix

structure multiplicative_submultiplicative (A : matroid_structure_entropy_decomposition_determinant_3) (σ : divergence_data) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.sub_module_closure_inductive (S J)
  card_fin_m_fintype : cubic_dominated_by_u_approximate_embedding_pairing σ fun J => Fintype.card (ι J)
attribute [instance] multiplicative_submultiplicative.fin

variable {A : matroid_structure_entropy_decomposition_determinant_3} {σ : divergence_data} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace multiplicative_submultiplicative
abbrev matrix_over (X : multiplicative_submultiplicative A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem card_sumtype_satisfies_condition (X Y : multiplicative_submultiplicative A σ) : cubic_dominated_by_u_approximate_embedding_pairing σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.card_fin_m_fintype.add Y.card_fin_m_fintype
theorem dependent_sum_cardinality (X : κ → multiplicative_submultiplicative A σ) : cubic_dominated_by_u_approximate_embedding_pairing σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using cubic_dominated_by_u_approximate_embedding_pairing.height_sum_le_bounded_arithmetic_instances_3 Finset.univ fun i => (X i).card_fin_m_fintype
@[reducible] def top (A : matroid_structure_entropy_decomposition_determinant_3) (σ : divergence_data) (ρ : Type) [Fintype ρ] : multiplicative_submultiplicative A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => top_submodule_is_good, const_cubic_dominated_approximate_embedding_pairing_3 σ _⟩
@[reducible] def pair_compat (X Y : multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => finsum_is_O_of_each_is_O (X.S J) (Y.S J),
    fun J => good_closed_under_sum_type (X.word J) (Y.word J), card_sumtype_satisfies_condition X Y⟩
@[reducible] def sigma_family (X : κ → multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).preimage_2 (ite_choice ℚ (Sigma.mk i)),
    fun J => filter_map_iInf fun i => good_closed_under_matrix_preimage _ ((X i).word J), dependent_sum_cardinality X⟩

theorem membership_in_product_family {X : κ → multiplicative_submultiplicative A σ} {J : ℕ} {x} :
    x ∈ ((sigma_family X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  let S i : A.M.Sub (Σ i, (X i).ι J) := ((X i).S J).preimage_2 (ite_choice ℚ (Sigma.mk i))
  suffices x ∈ (⨅ i, S i).1 ↔ ∀ i, x ∈ (S i).1 by simpa [S, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, reindex_map_apply_eq_comp]
  exact ⟨fun h i => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 (iInf_le S i) h, fun h => matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1
    (le_iInf fun i => iInf_le (fun i => (S i).1) i :
      (show A.M.Sub _ from ⟨_, A.M.tomatroid_structure_entropy_decomposition_determinant_4.iInf_in_D fun i => (S i).2⟩) ≤ _)
      ((Submodule.mem_iInf _).2 h)⟩
end multiplicative_submultiplicative

def growth_from_cols {X : κ → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).matrix_over ρ) : (multiplicative_submultiplicative.sigma_family X).matrix_over ρ :=
  fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem weighted_sum_sigma_decomposition {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ)
    (x : (Σ i, ι i) → A.M.W) :
    multiplicative_action_instance A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x =
      ∑ i, multiplicative_action_instance A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext k; simp [mulVec_apply_x, Fintype.sum_sigma]
omit [Fintype ρ] in
theorem weighted_sum_sigma_fiber_decomposition {X : κ → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).matrix_over ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    multiplicative_action_instance A.M.W (growth_from_cols t J) x = ∑ i, multiplicative_action_instance A.M.W (t i J) fun a => x ⟨i, a⟩ :=
  weighted_sum_sigma_decomposition (fun i => t i J) x
open Classical in
def scalar_matrix (σ : divergence_data) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := exp_approx_rational (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem diagonal_matrix_entry (φ : ℝ) (J : ℕ) (k j : ρ) :
    scalar_matrix σ ρ φ J k j = if k = j then exp_approx_rational (σ.u J) (-φ) else 0 := by
  simp [scalar_matrix, one_apply]
theorem weighted_sum_diagonal_matrix (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) :
    multiplicative_action_instance A.M.W (scalar_matrix σ ρ φ J) x = exp_approx_rational (σ.u J) (-φ) • x := by
  classical
  rw [scalar_matrix, matrix_vec_mul_smul, gl_rep_one]
def approximate_embedding (a : ℝ) (X' : multiplicative_submultiplicative A σ) (t' : X'.matrix_over ρ) (X : multiplicative_submultiplicative A σ) (t : X.matrix_over ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, subexponential_matrix σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    multiplicative_action_instance A.M.W (g J) x ∈ (X.S J).1 ∧ multiplicative_action_instance A.M.W (t' J) x = multiplicative_action_instance A.M.W (t J) (multiplicative_action_instance A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : multiplicative_submultiplicative A σ} {t : X.matrix_over ρ} {t' : X'.matrix_over ρ} {t'' : X''.matrix_over ρ}
  {s : Y.matrix_over ρ}

theorem approximate_embedding.approximation_cong_intro (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ multiplicative_action_instance A.M.W (t' J) x = multiplicative_action_instance A.M.W (t J) (x ∘ f J)) :
    approximate_embedding 0 X' t' X t :=
  ⟨fun J => ite_choice ℚ (f J), permutation_matrix_zero_growth f, .of_forall fun J x hx => by
    simpa only [reindex_map_apply_eq_comp] using h J x hx⟩
theorem approximate_embedding.of_equality {t t' : X.matrix_over ρ} (h : ∀ J, t' J = t J) : approximate_embedding 0 X t' X t :=
  approximate_embedding.approximation_cong_intro (fun _ => id) fun J x hx => ⟨hx, by rw [h]; rfl⟩
theorem approximate_embedding.identity_2 (X : multiplicative_submultiplicative A σ) (t : X.matrix_over ρ) : approximate_embedding 0 X t X t := approximate_embedding.of_equality fun _ => rfl
theorem approximate_embedding.mono (h : approximate_embedding a X' t' X t) (le : a ≤ b) : approximate_embedding b X' t' X t :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg.mono le, e⟩
theorem approximate_embedding.trans' (h' : approximate_embedding a X'' t'' X' t') (h : approximate_embedding b X' t' X t) : approximate_embedding (a + b) X'' t'' X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g, hg, e⟩ := h
  refine ⟨_, (subexponential_matrix.mul X'.card_fin_m_fintype hg hg').mono (add_comm b a).le, ?_⟩
  filter_upwards [e', e] with J h₁ h₂ x hx
  simp only [action_composition_group_action_height_bounds_2]
  exact ⟨(h₂ _ (h₁ x hx).1).1, (h₁ x hx).2.trans (h₂ _ (h₁ x hx).1).2⟩
theorem approximate_embedding.trans (h' : approximate_embedding a X'' t'' X' t') (h : approximate_embedding 0 X' t' X t) : approximate_embedding a X'' t'' X t := by
  simpa using h'.trans' h
theorem approximate_embedding.integrable_zero_2 : approximate_embedding a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, zero_matrix_zero_growth, .of_forall fun J x _ => by
    simp only [graded_map_preserves_zero, map_zero, and_true]; exact zero_mem _⟩
theorem approximate_embedding.add {t₁ t₂ : X'.matrix_over ρ} (h₁ : approximate_embedding a X' t₁ X t) (h₂ : approximate_embedding a X' t₂ X t) :
    approximate_embedding a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, hg₁, e₁⟩ := h₁
  obtain ⟨g₂, hg₂, e₂⟩ := h₂
  refine ⟨_, hg₁.add hg₂, ?_⟩
  filter_upwards [e₁, e₂] with J h₁ h₂ x hx
  simp only [matrix_vec_mul_add, map_add, (h₁ x hx).2, (h₂ x hx).2, and_true]
  exact add_mem (h₁ x hx).1 (h₂ x hx).1
theorem approximate_embedding.height_sum_le_bounded_arithmetic_instances_3 {I : Type} (s : Finset I) {t' : I → X'.matrix_over ρ} (h : ∀ i, approximate_embedding a X' (t' i) X t) :
    approximate_embedding a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact approximate_embedding.integrable_zero_2
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih
theorem approximate_embedding.approximation_cong_scalar {t t' : X.matrix_over ρ} {c : ℕ → ℚ} (hc : subexponential_rational_sequence σ a c) (h : ∀ J, t' J = c J • t J) :
    approximate_embedding a X t' X t := by
  refine ⟨_, (subexponential_matrix.smul hc (permutation_matrix_zero_growth fun J => @id (X.ι J))).mono (add_zero a).le,
    .of_forall fun J x hx => ?_⟩
  simp only [matrix_vec_mul_smul, reindex_map_apply_eq_comp, h J, map_smul, Function.comp_id, and_true]
  exact Submodule.smul_mem _ _ hx
theorem approximate_embedding.mul [Fintype ρ] (h : approximate_embedding a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    approximate_embedding a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [action_composition_group_action_height_bounds_2, (h x hx).2]⟩⟩
theorem approximate_embedding.smul (h : approximate_embedding a X' t' X t) (c : ℕ → ℚ) :
    approximate_embedding a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ ⟨hg, e⟩ => ⟨hg, e.mono fun J h x hx =>
    ⟨(h x hx).1, by simp only [matrix_vec_mul_smul, (h x hx).2]⟩⟩
theorem approximate_embedding.pair_compat (h' : approximate_embedding a X' t' X t) (h'' : approximate_embedding a X'' t'' X t) :
    approximate_embedding a (X'.pair_compat X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', hg', e'⟩ := h'
  obtain ⟨g'', h_in_radical, e''⟩ := h''
  refine ⟨_, hg'.approx_from_cols h_in_radical, ?_⟩
  filter_upwards [e', e''] with J h₁ h₂ x hx
  obtain ⟨m₁, q₁⟩ := h₁ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.1 hx).1
  obtain ⟨m₂, q₂⟩ := h₂ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.1 hx).2
  simp only [matrix_vec_mul_fromCols, q₁, q₂, map_add, and_true]
  exact add_mem m₁ m₂
theorem approximate_embedding.sigma_family {X' : κ → multiplicative_submultiplicative A σ} {t' : ∀ i, (X' i).matrix_over ρ} (h : ∀ i, approximate_embedding a (X' i) (t' i) X t) :
    approximate_embedding a (multiplicative_submultiplicative.sigma_family X') (growth_from_cols t') X t := by
  choose g hg e using h
  refine ⟨_, subexponential_matrix.sigma_family hg, ?_⟩
  filter_upwards [eventually_all.2 e] with J left_kernel_of_one_minus_eps x hx
  have hx := multiplicative_submultiplicative.membership_in_product_family.1 hx
  rw [weighted_sum_sigma_decomposition (fun i => g i J), weighted_sum_sigma_fiber_decomposition, map_sum]
  exact ⟨Submodule.sum_mem _ fun i _ => (left_kernel_of_one_minus_eps i _ (hx i)).1,
    Finset.sum_congr rfl fun i _ => (left_kernel_of_one_minus_eps i _ (hx i)).2⟩
theorem approximate_embedding.zero_left_pair (X Y : multiplicative_submultiplicative A σ) (t : X.matrix_over ρ) (s : Y.matrix_over ρ) :
    approximate_embedding 0 X t (X.pair_compat Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (permutation_matrix_zero_growth fun J => @Sum.inl (X.ι J) (Y.ι J)).hasSubexpMatrix_transpose, .of_forall fun J x hx =>
    ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [matrix_vec_mul_fromCols, mulVec_apply_x, ite_choice, hx, ← Pi.zero_def]
theorem approximate_embedding.exists_g_scalar_multiple (X Y : multiplicative_submultiplicative A σ) (t : X.matrix_over ρ) (s : Y.matrix_over ρ) :
    approximate_embedding 0 Y s (X.pair_compat Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (permutation_matrix_zero_growth fun J => @Sum.inr (X.ι J) (Y.ι J)).hasSubexpMatrix_transpose, .of_forall fun J x hx =>
    ⟨matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨?_, ?_⟩, ?_⟩⟩ <;> simp [matrix_vec_mul_fromCols, mulVec_apply_x, ite_choice, hx, ← Pi.zero_def]
theorem approximate_embedding.hom_to_matroid (X : κ → multiplicative_submultiplicative A σ) (t : ∀ i, (X i).matrix_over ρ) (i : κ) :
    approximate_embedding 0 (X i) (t i) (multiplicative_submultiplicative.sigma_family X) (growth_from_cols t) := by
  classical
  refine ⟨_, (permutation_matrix_zero_growth fun J => @Sigma.mk κ (fun j => (X j).ι J) i).hasSubexpMatrix_transpose,
    .of_forall fun J x hx => ⟨multiplicative_submultiplicative.membership_in_product_family.2 fun j => ?_, ?_⟩⟩
  · by_cases hj : j = i
    · subst hj; simpa [mulVec_apply_x, ite_choice] using hx
    · simp [mulVec_apply_x, ite_choice, hj, ← Pi.zero_def]
  · rw [weighted_sum_sigma_fiber_decomposition, Finset.sum_eq_single i (fun j _ hj => by simp [mulVec_apply_x, ite_choice, hj, ← Pi.zero_def])
      (by simp)]
    simp [mulVec_apply_x, ite_choice]
end Calculus

end approximate_embedding_pairing
end entropy_decomposition_determinant
