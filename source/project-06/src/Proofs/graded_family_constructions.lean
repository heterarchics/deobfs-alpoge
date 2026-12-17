module

public import Proofs.exp_approx_divergence
public import Proofs.empty_module_7

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace approximate_embedding_pairing
open adelic_structure matroid_structure_entropy_decomposition_determinant_2.Sub Matrix

structure multiplicative_submultiplicative (A : adelic_structure) (σ : divergence_data) where
  ι : ℕ → Type
  [fin : ∀ J, Fintype (ι J)]
  S : ∀ J, A.M.Sub (ι J)
  word : ∀ J, A.sub_module_closure_inductive (S J)
  card_is_finite : cubic_dominated σ fun J => Fintype.card (ι J)
attribute [instance] multiplicative_submultiplicative.fin

variable {A : adelic_structure} {σ : divergence_data} {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ]

namespace multiplicative_submultiplicative
abbrev lattice_scaling_condition (X : multiplicative_submultiplicative A σ) (ρ : Type) : Type := ∀ J, Matrix ρ (X.ι J) ℚ

theorem card_sumtype_satisfies_condition (X Y : multiplicative_submultiplicative A σ) : cubic_dominated σ fun J => Fintype.card (X.ι J ⊕ Y.ι J) := by
  simpa only [Fintype.card_sum] using X.card_is_finite.add Y.card_is_finite
theorem card_sigma_satisfies_condition (X : κ → multiplicative_submultiplicative A σ) : cubic_dominated σ fun J => Fintype.card (Σ i, (X i).ι J) := by
  simpa only [Fintype.card_sigma] using cubic_dominated.eval_finset_sum_valuation_height_bounds_5 Finset.univ fun i => (X i).card_is_finite

@[reducible] def top (A : adelic_structure) (σ : divergence_data) (ρ : Type) [Fintype ρ] : multiplicative_submultiplicative A σ :=
  ⟨fun _ => ρ, fun _ => ⊤, fun _ => top_vanishing, const_cubic_dominated_approximate_embedding_pairing_2 σ _⟩
@[reducible] def binary_sum (X Y : multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ :=
  ⟨fun J => X.ι J ⊕ Y.ι J, fun J => sub_equiv_congr (X.S J) (Y.S J), fun J => vanishing_product (X.word J) (Y.word J), card_sumtype_satisfies_condition X Y⟩
@[reducible] def approx_pi (X : κ → multiplicative_submultiplicative A σ) : multiplicative_submultiplicative A σ :=
  ⟨fun J => Σ i, (X i).ι J, fun J => ⨅ i, ((X i).S J).reindex_T (if_then_pick ℚ (Sigma.mk i)),
    fun J => generic_iInf fun i => vanishing_map_backward _ ((X i).word J), card_sigma_satisfies_condition X⟩

theorem sigma_subset_characterization {X : κ → multiplicative_submultiplicative A σ} {J : ℕ} {x} :
    x ∈ ((approx_pi X).S J).1 ↔ ∀ i, (fun a => x ⟨i, a⟩) ∈ ((X i).S J).1 := by
  dsimp only
  rw [← Finset.inf_univ_eq_iInf]
  refine (submodule_inf_mem_iff_submodule_lattice_operations_3 (M := A.M.tomatroid_structure_entropy_decomposition_determinant_2)).trans (forall_congr' fun i => ?_)
  rw [imp_iff_right (Finset.mem_univ i)]
  exact sub_comap_of_linearMap_mem
end multiplicative_submultiplicative

def sup_map_matrix {X : κ → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).lattice_scaling_condition ρ) : (multiplicative_submultiplicative.approx_pi X).lattice_scaling_condition ρ := fun J => of fun j p => t p.1 J j p.2

omit [Fintype ρ] in
theorem pairing_sigma_decomposition {ι : κ → Type} [∀ i, Fintype (ι i)] (t : ∀ i, Matrix ρ (ι i) ℚ) (x : (Σ i, ι i) → A.M.W) :
    base_tag_true A.M.W (of fun j (p : Σ i, ι i) => t p.1 j p.2) x = ∑ i, base_tag_true A.M.W (t i) fun a => x ⟨i, a⟩ := by
  funext j
  simp only [mulVec_apply_x, Finset.sum_apply, Fintype.sum_sigma, of_apply]

omit [Fintype ρ] in
theorem pairing_sigma_family_decomposition {X : κ → multiplicative_submultiplicative A σ} (t : ∀ i, (X i).lattice_scaling_condition ρ) (J : ℕ) (x : (Σ i, (X i).ι J) → A.M.W) :
    base_tag_true A.M.W (sup_map_matrix t J) x = ∑ i, base_tag_true A.M.W (t i J) fun a => x ⟨i, a⟩ := pairing_sigma_decomposition (fun i => t i J) x

open Classical in
def scalar_matrix (σ : divergence_data) (ρ : Type) (φ : ℝ) (J : ℕ) : Matrix ρ ρ ℚ := exp_approx_rational (σ.u J) (-φ) • 1

open Classical in
omit [Fintype ρ] in
theorem scalar_matrix_entry (φ : ℝ) (J : ℕ) (k j : ρ) : scalar_matrix σ ρ φ J k j = if k = j then exp_approx_rational (σ.u J) (-φ) else 0 := by
  simp [scalar_matrix, one_apply]

theorem scalar_matrix_pairing (φ : ℝ) (J : ℕ) (x : ρ → A.M.W) : base_tag_true A.M.W (scalar_matrix σ ρ φ J) x = exp_approx_rational (σ.u J) (-φ) • x := by
  classical
  rw [scalar_matrix, matrix_toLin_smul_apply, mulVec_one_x]

def approximate_embedding (a : ℝ) (X' : multiplicative_submultiplicative A σ) (t' : X'.lattice_scaling_condition ρ) (X : multiplicative_submultiplicative A σ) (t : X.lattice_scaling_condition ρ) : Prop :=
  ∃ g : ∀ J, Matrix (X.ι J) (X'.ι J) ℚ, subexponential_matrix σ a g ∧ ∀ᶠ J in (σ.𝒰 : Filter ℕ), ∀ x ∈ (X'.S J).1,
    base_tag_true A.M.W (g J) x ∈ (X.S J).1 ∧ base_tag_true A.M.W (t' J) x = base_tag_true A.M.W (t J) (base_tag_true A.M.W (g J) x)

section Calculus
omit [Fintype ρ] [Fintype ρ']
variable {a b : ℝ} {X X' X'' Y : multiplicative_submultiplicative A σ} {t : X.lattice_scaling_condition ρ} {t' : X'.lattice_scaling_condition ρ} {t'' : X''.lattice_scaling_condition ρ} {s : Y.lattice_scaling_condition ρ}

theorem approximate_embedding.approximate_embedding_of_map (f : ∀ J, X.ι J → X'.ι J) (h : ∀ J, ∀ x ∈ (X'.S J).1,
    x ∘ f J ∈ (X.S J).1 ∧ base_tag_true A.M.W (t' J) x = base_tag_true A.M.W (t J) (x ∘ f J)) : approximate_embedding 0 X' t' X t :=
  ⟨_, hasSubexpMatrix_indicator f, .of_forall fun J x hx => by simpa only [reindex_map_apply_eq_comp] using h J x hx⟩

theorem approximate_embedding.approx_eq_gamma {t t' : X.lattice_scaling_condition ρ} (h : ∀ J, t' J = t J) : approximate_embedding 0 X t' X t :=
  .approximate_embedding_of_map (fun _ => id) fun J _ hx => ⟨hx, by rw [h]; rfl⟩

theorem approximate_embedding.Le_refl (X : multiplicative_submultiplicative A σ) (t : X.lattice_scaling_condition ρ) : approximate_embedding 0 X t X t := .approx_eq_gamma fun _ => rfl

theorem approximate_embedding.mono (h : approximate_embedding a X' t' X t) (le : a ≤ b) : approximate_embedding b X' t' X t :=
  h.imp fun _ hg => ⟨hg.1.mono le, hg.2⟩

theorem approximate_embedding.trans' (h' : approximate_embedding a X'' t'' X' t') (h : approximate_embedding b X' t' X t) : approximate_embedding (a + b) X'' t'' X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g, n, h⟩ := h
  refine ⟨fun J => g J * g' J, add_comm b a ▸ n.mul X'.card_is_finite n', ?_⟩
  filter_upwards [h', h] with J h' h x hx
  obtain ⟨m', e'⟩ := h' x hx
  rw [mulVec_mul_assoc, e']
  exact h _ m'

theorem approximate_embedding.trans (h' : approximate_embedding a X'' t'' X' t') (h : approximate_embedding 0 X' t' X t) : approximate_embedding a X'' t'' X t :=
  add_zero a ▸ h'.trans' h

theorem approximate_embedding.zero_2 : approximate_embedding a X' (fun _ => 0) X t :=
  ⟨fun _ => 0, hasSubexpMatrix_zero, .of_forall fun J x _ => by simp⟩

theorem approximate_embedding.add {t₁ t₂ : X'.lattice_scaling_condition ρ} (h₁ : approximate_embedding a X' t₁ X t) (h₂ : approximate_embedding a X' t₂ X t) :
    approximate_embedding a X' (fun J => t₁ J + t₂ J) X t := by
  obtain ⟨g₁, n₁, h₁⟩ := h₁
  obtain ⟨g₂, n₂, h₂⟩ := h₂
  refine ⟨_, n₁.add n₂, ?_⟩
  filter_upwards [h₁, h₂] with J h₁ h₂ x hx
  rw [mulVec_add_2, mulVec_add_2, map_add, (h₁ x hx).2, (h₂ x hx).2]
  exact ⟨add_mem (h₁ x hx).1 (h₂ x hx).1, rfl⟩

theorem approximate_embedding.eval_finset_sum_valuation_height_bounds_5 {I : Type} (s : Finset I) {t' : I → X'.lattice_scaling_condition ρ} (h : ∀ i, approximate_embedding a X' (t' i) X t) :
    approximate_embedding a X' (fun J => ∑ i ∈ s, t' i J) X t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using approximate_embedding.zero_2
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem approximate_embedding.approx_scalar_family {t t' : X.lattice_scaling_condition ρ} {c : ℕ → ℚ} (hc : subexponential_rational_sequence σ a c) (h : ∀ J, t' J = c J • t J) :
    approximate_embedding a X t' X t := by
  refine ⟨_, add_zero a ▸ (hasSubexpMatrix_indicator fun _ => id).smul hc, .of_forall fun J x hx => ?_⟩
  rw [h, matrix_toLin_smul_apply, matrix_toLin_smul_apply, reindex_map_apply_eq_comp, _root_.map_smul]
  exact ⟨(X.S J).1.smul_mem _ hx, rfl⟩

theorem approximate_embedding.mul [Fintype ρ] (h : approximate_embedding a X' t' X t) (p : ℕ → Matrix ρ' ρ ℚ) :
    approximate_embedding a X' (fun J => p J * t' J) X fun J => p J * t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J left_kernel_of_one_minus_eps x hx => ⟨(left_kernel_of_one_minus_eps x hx).1, by rw [mulVec_mul_assoc, mulVec_mul_assoc, (left_kernel_of_one_minus_eps x hx).2]⟩⟩

theorem approximate_embedding.smul (h : approximate_embedding a X' t' X t) (c : ℕ → ℚ) : approximate_embedding a X' (fun J => c J • t' J) X fun J => c J • t J :=
  h.imp fun _ hg => ⟨hg.1, hg.2.mono fun J left_kernel_of_one_minus_eps x hx => ⟨(left_kernel_of_one_minus_eps x hx).1, by rw [matrix_toLin_smul_apply, matrix_toLin_smul_apply, (left_kernel_of_one_minus_eps x hx).2]⟩⟩

theorem approximate_embedding.binary_sum (h' : approximate_embedding a X' t' X t) (h'' : approximate_embedding a X'' t'' X t) :
    approximate_embedding a (X'.binary_sum X'') (fun J => fromCols (t' J) (t'' J)) X t := by
  obtain ⟨g', n', h'⟩ := h'
  obtain ⟨g'', n'', h''⟩ := h''
  refine ⟨_, n'.hasSubexpMatrix_fromCols n'', ?_⟩
  filter_upwards [h', h''] with J h' h'' x hx
  obtain ⟨hx', hx''⟩ := mem_sub_sup.1 hx
  rw [matrix_toLin_fromCols, matrix_toLin_fromCols, map_add, (h' _ hx').2, (h'' _ hx'').2]
  exact ⟨add_mem (h' _ hx').1 (h'' _ hx'').1, rfl⟩

theorem approximate_embedding.approx_pi {X' : κ → multiplicative_submultiplicative A σ} {t' : ∀ i, (X' i).lattice_scaling_condition ρ} (h : ∀ i, approximate_embedding a (X' i) (t' i) X t) :
    approximate_embedding a (multiplicative_submultiplicative.approx_pi X') (sup_map_matrix t') X t := by
  choose g n h using h
  refine ⟨_, subexponential_matrix.approx_pi n, ?_⟩
  filter_upwards [eventually_all.2 h] with J h x hx
  rw [pairing_sigma_family_decomposition, pairing_sigma_decomposition fun i => g i J, map_sum]
  exact ⟨sum_mem fun i _ => (h i _ (multiplicative_submultiplicative.sigma_subset_characterization.1 hx i)).1,
    Finset.sum_congr rfl fun i _ => (h i _ (multiplicative_submultiplicative.sigma_subset_characterization.1 hx i)).2⟩

theorem approximate_embedding.sum_elim_inl (X Y : multiplicative_submultiplicative A σ) (t : X.lattice_scaling_condition ρ) (s : Y.lattice_scaling_condition ρ) :
    approximate_embedding 0 X t (X.binary_sum Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (hasSubexpMatrix_indicator fun J => (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J)).hasSubexpMatrix_transpose, .of_forall fun J x hx => ?_⟩
  have e : base_tag_true A.M.W (if_then_pick ℚ (Sum.inl : X.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim x 0 := by
    ext (i | i) <;> simp [mulVec_apply_x, if_then_pick]
  rw [e, matrix_toLin_fromCols]
  exact ⟨⟨hx, (Y.S J).1.zero_mem⟩, ((congrArg _ (map_zero _)).trans (add_zero _)).symm⟩

theorem approximate_embedding.approx_snd_col_pair (X Y : multiplicative_submultiplicative A σ) (t : X.lattice_scaling_condition ρ) (s : Y.lattice_scaling_condition ρ) :
    approximate_embedding 0 Y s (X.binary_sum Y) fun J => fromCols (t J) (s J) := by
  classical
  refine ⟨_, (hasSubexpMatrix_indicator fun J => (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J)).hasSubexpMatrix_transpose, .of_forall fun J x hx => ?_⟩
  have e : base_tag_true A.M.W (if_then_pick ℚ (Sum.inr : Y.ι J → X.ι J ⊕ Y.ι J))ᵀ x = Sum.elim (0 : X.ι J → A.M.W) x := by
    ext (i | i) <;> simp [mulVec_apply_x, if_then_pick]
  rw [e, matrix_toLin_fromCols]
  exact ⟨⟨(X.S J).1.zero_mem, hx⟩, ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm⟩

theorem approximate_embedding.hom_to_matroid (X : κ → multiplicative_submultiplicative A σ) (t : ∀ i, (X i).lattice_scaling_condition ρ) (i : κ) : approximate_embedding 0 (X i) (t i) (multiplicative_submultiplicative.approx_pi X) (sup_map_matrix t) := by
  classical
  refine ⟨_, (hasSubexpMatrix_indicator fun J => Sigma.mk (β := fun i => (X i).ι J) i).hasSubexpMatrix_transpose, .of_forall fun J x hx => ?_⟩
  have e : ∀ i', (fun a => base_tag_true A.M.W (if_then_pick ℚ (Sigma.mk (β := fun i => (X i).ι J) i))ᵀ x ⟨i', a⟩) =
      Pi.single (M := fun i => (X i).ι J → A.M.W) i x i' := fun i' => by
    funext a
    by_cases h : i' = i
    · subst h
      simp [mulVec_apply_x, if_then_pick]
    · simp [mulVec_apply_x, if_then_pick, h]
  rw [pairing_sigma_family_decomposition, multiplicative_submultiplicative.sigma_subset_characterization]
  simp only [e]
  refine ⟨fun i' => ?_, ?_⟩
  · by_cases h : i' = i
    · subst h
      rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h]
      exact zero_mem _
  · rw [Finset.sum_eq_single i (fun i' _ h => by rw [Pi.single_eq_of_ne h, map_zero]) (by simp), Pi.single_eq_same]
end Calculus

end approximate_embedding_pairing
end entropy_decomposition_determinant
