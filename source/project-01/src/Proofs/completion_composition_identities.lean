import Proofs.spectral_operator_sl2

set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

open operator_data_spectral_sl2_analytic

namespace p_adic_quotient_completion

variable {S S₀ S₁ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
  [InnerProductSpace ℂ S₀] [NormedAddCommGroup S₁] [InnerProductSpace ℂ S₁]

theorem completion_comp_composition (f : S₀ →L[ℂ] S₁) (g : S →L[ℂ] S₀) (u : Completion S) :
    (f ∘L g).completion u = f.completion (g.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f ∘L g).completion.continuous (f.completion.continuous.comp g.completion.continuous)
  | ih a => simp

theorem completion_comp_product (f g : S →L[ℂ] S) (u : Completion S) : (f * g).completion u = f.completion (g.completion u) :=
  completion_comp_composition f g u

theorem completion_comp_left_inverse (f : S₀ →L[ℂ] S) (g : S →L[ℂ] S₀) (h : ∀ u, f (g u) = u) (u : Completion S) :
    f.completion (g.completion u) = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (f.completion.continuous.comp g.completion.continuous) continuous_id
  | ih a => simp [h]

theorem completion_comp_triple_product (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) (u : Completion S₀) :
    (conjugate_operator e e' y).completion u = e.completion (y.completion (e'.completion u)) := by
  unfold conjugate_operator
  rw [completion_comp_composition, completion_comp_composition]

theorem completion_adjoint_pairing (x x' : S →L[ℂ] S) (h : auxiliary_data_transcendence_bounded_freeness (to_end x) (to_end x')) (u v : Completion S) :
    ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (x.completion.continuous.comp continuous_fst) continuous_snd)
      (Continuous.inner (𝕜 := ℂ) continuous_fst (x'.completion.continuous.comp continuous_snd))
  | ih a b => simpa using h a b

variable {P : operator_data_spectral_sl2_analytic S} {P₀ : operator_data_spectral_sl2_analytic S₀} {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S}

theorem completion_sigma_adjoint_pairing (hI : P.isomorphism_props P₀ e e') (u v : Completion S) :
    ⟪e.completion u, P₀.σ.completion (e.completion v)⟫_ℂ = ⟪u, P.σ.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq (Continuous.inner (𝕜 := ℂ) (e.completion.continuous.comp continuous_fst)
        (P₀.σ.completion.continuous.comp (e.completion.continuous.comp continuous_snd)))
      (Continuous.inner (𝕜 := ℂ) continuous_fst (P.σ.completion.continuous.comp continuous_snd))
  | ih a b => simpa [operator_data_spectral_sl2_analytic.Q] using hI.Q a b

theorem isometry_symmetric (hI : P.isomorphism_props P₀ e e') : P₀.isomorphism_props P e' e where
  n_eq := hI.n_eq.symm
  left := hI.right
  right := hI.left
  d u := by
    have := congrArg e' (hI.d (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  h u := by
    have := congrArg e' (hI.h (e' u))
    rw [hI.left, hI.right] at this
    exact this.symm
  Q u v := by rw [← hI.Q, hI.right, hI.right]

theorem eigenvalue_transfer_completion {X : Module.End ℂ S} {X₀ : Module.End ℂ S₀} (f g : S →L[ℂ] S₀) (h : ∀ s, f (X s) = X₀ (g s))
    {u a : Completion S} (hl : structure_good_function X u a) : structure_good_function X₀ (g.completion u) (f.completion a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => g (s j), ?_, ?_⟩
  · refine ((g.completion.continuous.tendsto u).comp h1).congr fun j => ?_
    simp
  · refine ((f.completion.continuous.tendsto a).comp h2).congr fun j => ?_
    simp [h]

theorem eigenvalue_negation {X : Module.End ℂ S} {u a : Completion S} (hl : structure_good_function X u a) : structure_good_function X (-u) (-a) := by
  obtain ⟨s, h1, h2⟩ := hl
  refine ⟨fun j => -s j, h1.neg.congr fun j => ?_, h2.neg.congr fun j => ?_⟩
  · rw [Completion.coe_neg]
  · rw [map_neg, Completion.coe_neg]

theorem eigenvalue_orthogonality {X : Module.End ℂ S} {u a w : Completion S} (hl : structure_good_function X u a) (hw : is_orthogonal_family X w) : ⟪a, w⟫_ℂ = 0 := by
  obtain ⟨s, -, h2⟩ := hl
  have h3 : Tendsto (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) atTop (𝓝 ⟪a, w⟫_ℂ) :=
    h2.inner tendsto_const_nhds
  have h4 : (fun j => ⟪((X (s j) : S) : Completion S), w⟫_ℂ) = fun _ => 0 := funext fun j => hw (s j)
  rw [h4] at h3
  exact tendsto_nhds_unique h3 tendsto_const_nhds

theorem derivation_vanishes_on_invariant_completion_composition_eigenvalue_transfer (hd : P.d = P.d_plus + P.d_minus) {u : Completion S} (h : P.vanishing_under_operators u) : structure_good_function P.d u 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s, h1, ?_⟩
  have h3 := (h2 P.d_plus (by simp)).add (h2 P.d_minus (by simp))
  have h4 := ((Completion.continuous_coe S).tendsto _).comp h3
  rw [add_zero, Completion.coe_zero] at h4
  refine h4.congr fun j => ?_
  rw [hd]
  rfl

theorem sigma_derivation_inner_product_identity (hσ : auxiliary_data_transcendence_bounded_freeness (to_end P.σ) (to_end P.σ)) (s : S) (u : Completion S) :
    ⟪((P.d' s : S) : Completion S), u⟫_ℂ = -⟪((P.d (P.σ s) : S) : Completion S), P.σ.completion u⟫_ℂ := by
  have : P.d' s = -(P.σ (P.d (P.σ s))) := by simp [operator_data_spectral_sl2_analytic.d']
  rw [this, Completion.coe_neg, inner_neg_left, ← completion_adjoint_pairing _ _ hσ, ContinuousLinearMap.completion_apply_coe]

def cross_term_matrix {r : ℕ} (b : Fin r → Completion S) (β : Fin r → ℂ) : Completion S := ∑ i, β i • b i

variable {r r₀ r₁ : ℕ}

theorem co_sub (b : Fin r → Completion S) (u v : Completion S) : co b (u - v) = co b u - co b v := by
  funext i
  simp [co, inner_sub_right]

theorem co_map_linear_combination (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (f : S →L[ℂ] S₀) (β : Fin r → ℂ) :
    co b₀ (f.completion (cross_term_matrix b β)) = matrix_representation_spectral_sl2_analytic_2 b₀ b f *ᵥ β := by
  funext i
  show ⟪b₀ i, f.completion (∑ l, β l • b l)⟫_ℂ = ∑ l, ⟪b₀ i, f.completion (b l)⟫_ℂ * β l
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem inner_linear_combination_completion_composition_eigenvalue_transfer (b : Fin r → Completion S) (β : Fin r → ℂ) (w : Completion S) :
    ⟪cross_term_matrix b β, w⟫_ℂ = ∑ l, star (β l) * co b w l := by
  unfold cross_term_matrix
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [inner_smul_left]
  rfl

theorem sandwich_eq_four_smul (b : Fin r → Completion S) (x : S →L[ℂ] S) (A B : Matrix (Fin r) (Fin r₀) ℂ) (i j : Fin r₀) :
    (Aᴴ * self_matrix_representation b x * B) i j = ⟪cross_term_matrix b fun l => A l i, x.completion (cross_term_matrix b fun l => B l j)⟫_ℂ := by
  rw [inner_linear_combination_completion_composition_eigenvalue_transfer, co_map_linear_combination, Matrix.mul_assoc, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => rfl

structure good_basis_data (P : operator_data_spectral_sl2_analytic S) (b : Fin r → Completion S) : Prop where
  multi_index_sub_add_single : auxiliary_data_transcendence_bounded_freeness (to_end P.σ) (to_end P.σ)
  sq : P.σ * P.σ = 1
  fr : P.matrix_submodule_retraction b
  solve : ∀ a ∈ P.joint_orthogonal_complementᗮ, is_orthogonal_family P.d' a → ∃ u, structure_good_function P.d u a
  coeff_of_finset_monomial_sum_outside : ∀ u, co b u = 0 → u ∈ P.joint_orthogonal_complementᗮ

variable {b : Fin r → Completion S} {b₀ : Fin r₀ → Completion S₀}

theorem support_constraint (hK : structural_identities_prop) (hSo : orthogonal_complement_solvability_prop) (hM : basis_characterization_prop) (hP : P.main_hypothesis_hodge_spectral_operators_and_structures) (hb : P.matrix_submodule_retraction b) : good_basis_data P b := by
  obtain ⟨-, -, -, h4, h5, -⟩ := hK S P hP.1
  obtain ⟨-, -, -, -, -, -, -, z_sub_x_ne_zero, -⟩ := hM S P hP r b hb
  refine ⟨h4, h5, hb, fun a ha hp => ?_, fun u hu => (z_sub_x_ne_zero u).2.2.1 hu⟩
  obtain ⟨u, -, hu⟩ := hSo S P hP a ha (P.d, P.d') (by simp) hp
  exact ⟨u, hu⟩

theorem good_basis_data.mem_d_iff (G : good_basis_data P b) (u : Completion S) : is_orthogonal_family P.d' u ↔ is_orthogonal_family P.d (P.σ.completion u) := by
  constructor
  · intro h s
    have h1 := h (P.σ s)
    have h2 : P.σ (P.σ s) = s := congrArg (fun f : S →L[ℂ] S => f s) G.sq
    rw [sigma_derivation_inner_product_identity G.multi_index_sub_add_single, h2, neg_eq_zero] at h1
    exact h1
  · intro h s
    rw [sigma_derivation_inner_product_identity G.multi_index_sub_add_single, h (P.σ s), neg_zero]

theorem good_basis_data.basis_in_domain (G : good_basis_data P b) (i : Fin r) : b i ∈ P.joint_orthogonal_complement := by
  rw [← G.fr.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem good_basis_data.linear_comb_in_domain (G : good_basis_data P b) (β : Fin r → ℂ) : cross_term_matrix b β ∈ P.joint_orthogonal_complement :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (G.basis_in_domain i)

theorem good_basis_data.co_linear_combination (G : good_basis_data P b) (β : Fin r → ℂ) : co b (cross_term_matrix b β) = β :=
  funext fun i => G.fr.1.inner_right_fintype β i

theorem good_basis_data.split (G : good_basis_data P b) {z : Completion S} (hz : is_orthogonal_family P.d' z) : ∃ u, structure_good_function P.d u (z - cross_term_matrix b (co b z)) := by
  refine G.solve _ (G.coeff_of_finset_monomial_sum_outside _ ?_) fun s => ?_
  · rw [co_sub, G.co_linear_combination, sub_self]
  · rw [inner_sub_right, hz s, (G.linear_comb_in_domain _).2 s, sub_zero]

theorem good_basis_data.co_of_domain_d (G : good_basis_data P b) {u a : Completion S} (hl : structure_good_function P.d u a) : co b a = 0 :=
  funext fun i => inner_eq_zero_symm.1 (eigenvalue_orthogonality hl (G.basis_in_domain i).1)

theorem F_b_relation (G : good_basis_data P b) (G₀ : good_basis_data P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    {z : Completion S} (hz : is_orthogonal_family P.d' z) : co b₀ (f.completion z) = matrix_representation_spectral_sl2_analytic_2 b₀ b f *ᵥ co b z := by
  obtain ⟨u, hu⟩ := G.split hz
  have := G₀.co_of_domain_d (eigenvalue_transfer_completion f g h hu)
  rwa [map_sub, co_sub, co_map_linear_combination, sub_eq_zero] at this

theorem transition_matrix_compose (G : good_basis_data P b) (G₀ : good_basis_data P₀ b₀) (f g : S →L[ℂ] S₀) (h : ∀ s, f (P.d s) = P₀.d (g s))
    (b₁ : Fin r₁ → Completion S₁) (x : S₁ →L[ℂ] S) (hx : ∀ j, is_orthogonal_family P.d' (x.completion (b₁ j))) :
    matrix_representation_spectral_sl2_analytic_2 b₀ b f * matrix_representation_spectral_sl2_analytic_2 b b₁ x = matrix_representation_spectral_sl2_analytic_2 b₀ b₁ (f ∘L x) := by
  ext i j
  have h1 := congrFun (F_b_relation G G₀ f g h (hx j)) i
  rw [← completion_comp_composition] at h1
  exact h1.symm

theorem map_preserves_domain (G : good_basis_data P b) (G₀ : good_basis_data P₀ b₀) (hI : P.isomorphism_props P₀ e e') {z : Completion S} (hz : is_orthogonal_family P.d' z) :
    is_orthogonal_family P₀.d' (e.completion z) := by
  rw [G₀.mem_d_iff]
  intro s
  have h1 : ((P₀.d s : S₀) : Completion S₀) = e.completion ((P.d (e' s) : S) : Completion S) := by
    rw [ContinuousLinearMap.completion_apply_coe, hI.d, hI.right]
  rw [h1, completion_sigma_adjoint_pairing hI]
  exact (G.mem_d_iff z).1 hz _

theorem quadratic_form_entry (G : good_basis_data P b) (G₀ : good_basis_data P₀ b₀) (hI : P.isomorphism_props P₀ e e') :
    (matrix_representation_spectral_sl2_analytic_2 b b₀ e')ᴴ * self_matrix_representation b P.σ * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.σ := by
  ext i j
  have hz : ∀ j, is_orthogonal_family P.d' (e'.completion (b₀ j)) := fun j => map_preserves_domain G₀ G (isometry_symmetric hI) (G₀.basis_in_domain j).2
  obtain ⟨u1, h1⟩ := G.split (hz i)
  obtain ⟨primrec_snd_unpair, h2⟩ := G.split (hz j)
  have a1 := eigenvalue_orthogonality h1 ((G.mem_d_iff _).1 (G.linear_comb_in_domain (co b (e'.completion (b₀ j)))).2)
  have a2 := inner_eq_zero_symm.1 (eigenvalue_orthogonality h2 ((G.mem_d_iff _).1 (hz i)))
  have a_le_t_minus_invR_times_J_with_Q := completion_sigma_adjoint_pairing (isometry_symmetric hI) (b₀ i) (b₀ j)
  rw [completion_adjoint_pairing _ _ G.multi_index_sub_add_single, map_sub, inner_sub_right] at a2
  rw [inner_sub_left] at a1
  rw [sandwich_eq_four_smul]
  show ⟪cross_term_matrix b (co b (e'.completion (b₀ i))), P.σ.completion (cross_term_matrix b (co b (e'.completion (b₀ j))))⟫_ℂ =
    ⟪b₀ i, P₀.σ.completion (b₀ j)⟫_ℂ
  linear_combination a_le_t_minus_invR_times_J_with_Q - a1 - a2

theorem lam (hS : no_intermediate_weight) (U : Matrix (Fin r₀) (Fin r) ℂ) (U' : Matrix (Fin r) (Fin r₀) ℂ) (hU : U' * U = 1)
    (L Λ h : Matrix (Fin r) (Fin r) ℂ) (L₀ Λ₀ h₀ : Matrix (Fin r₀) (Fin r₀) ℂ) (s : sl2_triple_structure_spectral_sl2_analytic L Λ h) (s₀ : sl2_triple_structure_spectral_sl2_analytic L₀ Λ₀ h₀)
    (hL : U * L * U' = L₀) (hh : U * h * U' = h₀) : U * Λ * U' = Λ₀ := by
  have cm : ∀ x y : Matrix (Fin r) (Fin r) ℂ, U * x * U' * (U * y * U') = U * (x * y) * U' := fun x y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U' U, hU, Matrix.one_mul]
  have single_element : ∀ x y : Matrix (Fin r) (Fin r) ℂ,
      U * x * U' * (U * y * U') - U * y * U' * (U * x * U') = U * (x * y - y * x) * U' := fun x y => by
    rw [cm, cm, Matrix.mul_sub, Matrix.sub_mul]
  have h1 := single_element L Λ
  have h2 := single_element h Λ
  have e1 : L * Λ - Λ * L = h := s.commutator_eq_h
  have e2 : h * Λ - Λ * h = (-2 : ℂ) • Λ := s.hΛ
  have h_commutator_eq : L₀ * Λ₀ - Λ₀ * L₀ = h₀ := s₀.commutator_eq_h
  have h_commutator_2 : h₀ * Λ₀ - Λ₀ * h₀ = (-2 : ℂ) • Λ₀ := s₀.hΛ
  rw [hL, e1, hh] at h1
  rw [hh, e2, Matrix.mul_smul, Matrix.smul_mul] at h2
  generalize U * Λ * U' = Y at h1 h2 ⊢
  refine sub_eq_zero.1 (hS _ L₀ Λ₀ h₀ (Y - Λ₀) 1 s₀ ?_ ?_)
  · show L₀ * (Y - Λ₀) = (Y - Λ₀) * L₀
    rw [Matrix.mul_sub, Matrix.sub_mul, ← sub_eq_zero]
    have : L₀ * Y - L₀ * Λ₀ - (Y * L₀ - Λ₀ * L₀) = (L₀ * Y - Y * L₀) - (L₀ * Λ₀ - Λ₀ * L₀) := by abel
    rw [this, h1, h_commutator_eq, sub_self]
  · show h₀ * (Y - Λ₀) - (Y - Λ₀) * h₀ = (-(((1 : ℕ) : ℂ) + 1)) • (Y - Λ₀)
    have c : (-(((1 : ℕ) : ℂ) + 1)) = -2 := by norm_num
    rw [c, Matrix.mul_sub, Matrix.sub_mul, smul_sub, ← h2, ← h_commutator_2]
    abel

end p_adic_quotient_completion

open p_adic_quotient_completion in
theorem main_implication_chain_instance_spectral_sl2_analytic : no_intermediate_weight → structural_identities_prop → domain_invariance_prop → orthogonal_complement_solvability_prop → basis_characterization_prop → isomorphism_invariance_prop := by
  intro hS hK hSt hSo hM S _ _ P S₀ _ _ P₀ e e' r r₀ b b₀ hP hP₀ hI hb hb₀
  have G := support_constraint hK hSo hM hP hb
  have G₀ := support_constraint hK hSo hM hP₀ hb₀
  obtain ⟨-, hd, -, -, -, sigma_a_def, h_factor_nonzero_2, -⟩ := hK S P hP.1
  obtain ⟨-, m1, m1_exists, -, -, -, h_main_3, -⟩ := hM S P hP r b hb
  obtain ⟨-, hm_component, -, -, -, -, h_model_result, -, -, h_aux_component, -⟩ := hM S₀ P₀ hP₀ r₀ b₀ hb₀
  obtain ⟨st, keep⟩ := hSt S P hP
  have hz : ∀ j, is_orthogonal_family P.d' (e'.completion (b₀ j)) := fun j => map_preserves_domain G₀ G (isometry_symmetric hI) (G₀.basis_in_domain j).2
  have hz₀ : ∀ j, is_orthogonal_family P₀.d' (e.completion (b j)) := fun j => map_preserves_domain G G₀ hI (G.basis_in_domain j).2
  have u_le_u_sq : matrix_representation_spectral_sl2_analytic_2 b₀ b e * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = 1 := by
    have h1 : e ∘L e' = 1 := ContinuousLinearMap.ext hI.right
    rw [transition_matrix_compose G G₀ e e hI.d b₀ e' hz, h1]
    exact hm_component
  have h_matrix_product_one : matrix_representation_spectral_sl2_analytic_2 b b₀ e' * matrix_representation_spectral_sl2_analytic_2 b₀ b e = 1 := by
    have h1 : e' ∘L e = 1 := ContinuousLinearMap.ext hI.left
    rw [transition_matrix_compose G₀ G e' e' (isometry_symmetric hI).d b e hz₀, h1]
    exact m1
  have hr : ∀ j, rep b₀ b e e' j = e.completion (cross_term_matrix b fun l => matrix_representation_spectral_sl2_analytic_2 b b₀ e' l j) := fun _ => rfl
  have conjugate_clm : ∀ y ∈ P.adjoin_algebraic_of_algebraically_independent, ∀ y' : S →L[ℂ] S, (∀ s, y (P.d s) = P.d (y' s)) →
      matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b y * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ (conjugate_operator e e' y) := by
    intro y hy y' h
    have h1 : matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b y = matrix_representation_spectral_sl2_analytic_2 b₀ b (e ∘L y) :=
      transition_matrix_compose G G₀ e e hI.d b y fun j => (keep y hy _ (G.basis_in_domain j)).2
    rw [h1]
    exact transition_matrix_compose G G₀ (e ∘L y) (e ∘L y') (fun s => by simp [h, hI.d]) b₀ e' hz
  refine ⟨?_, u_le_u_sq, h_matrix_product_one, quadratic_form_entry G G₀ hI, fun s hs => ?_, fun y i j => ?_, fun j => ⟨?_, fun y hy => ?_⟩, fun hN => ?_⟩
  · have t := Matrix.trace_mul_comm (matrix_representation_spectral_sl2_analytic_2 b₀ b e) (matrix_representation_spectral_sl2_analytic_2 b b₀ e')
    rw [u_le_u_sq, h_matrix_product_one, Matrix.trace_one, Matrix.trace_one] at t
    simpa using t.symm
  · have hp : is_orthogonal_family P.d' (s : Completion S) := (G.mem_d_iff _).2 fun t => by
      rw [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe]
      have := hP.1.h_antisymmetry t s
      rw [hs] at this
      simpa [operator_data_spectral_sl2_analytic.Q] using this
    have := F_b_relation G G₀ e e hI.d hp
    rwa [ContinuousLinearMap.completion_apply_coe] at this
  · have h1 : self_matrix_representation b₀ P₀.σ * (matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b y * matrix_representation_spectral_sl2_analytic_2 b b₀ e') =
        (matrix_representation_spectral_sl2_analytic_2 b b₀ e')ᴴ * self_matrix_representation b (P.σ * y) * matrix_representation_spectral_sl2_analytic_2 b b₀ e' := by
      rw [← quadratic_form_entry G G₀ hI, ((m1_exists _ sigma_a_def).1 y).1]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrix_representation_spectral_sl2_analytic_2 b b₀ e') (matrix_representation_spectral_sl2_analytic_2 b₀ b e), h_matrix_product_one, Matrix.one_mul]
    rw [h1, sandwich_eq_four_smul, completion_comp_product, completion_comp_product, completion_comp_triple_product, hr i, hr j, completion_comp_left_inverse e' e hI.left, completion_sigma_adjoint_pairing hI]
  · obtain ⟨u, hu⟩ := G.split (hz j)
    have := eigenvalue_transfer_completion e e hI.d (eigenvalue_negation hu)
    rw [neg_sub, map_sub, completion_comp_left_inverse e e' hI.right] at this
    exact ⟨_, this⟩
  · rw [completion_comp_triple_product, hr j, completion_comp_left_inverse e' e hI.left]
    have := eigenvalue_transfer_completion e e hI.d (derivation_vanishes_on_invariant_completion_composition_eigenvalue_transfer hd ((st _).1.1 (keep y hy _ (G.linear_comb_in_domain fun l => matrix_representation_spectral_sl2_analytic_2 b b₀ e' l j))))
    rwa [map_zero] at this
  · have hL : matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.L * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.L := by
      rw [conjugate_clm P.L (Algebra.subset_adjoin (by simp)) P.L fun s => LinearMap.congr_fun hP.1.unique_min_weight_coeff.eq s]
      have := (h_aux_component P₀.d (by simp)).2.1 _ hN
      rwa [map_sub, sub_eq_zero] at this
    have hh : matrix_representation_spectral_sl2_analytic_2 b₀ b e * self_matrix_representation b P.h * matrix_representation_spectral_sl2_analytic_2 b b₀ e' = self_matrix_representation b₀ P₀.h := by
      have h0 : to_end P.h * P.d - P.d * to_end P.h = (1 : ℂ) • P.d := hP.1.hd
      have h2 : conjugate_operator e e' P.h = P₀.h := ContinuousLinearMap.ext fun u => by
        show e (P.h (e' u)) = P₀.h u
        rw [hI.h, hI.right]
      rw [conjugate_clm P.h h_factor_nonzero_2 (P.h + 1) fun s => ?_, h2]
      have h1 : P.h (P.d s) - P.d (P.h s) = (1 : ℂ) • P.d s := LinearMap.congr_fun h0 s
      rw [one_smul, sub_eq_iff_eq_add] at h1
      show P.h (P.d s) = P.d (P.h s + s)
      rw [map_add, h1, add_comm]
    exact ⟨hL, lam hS _ _ h_matrix_product_one _ _ _ _ _ _ h_main_3 h_model_result hL hh⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
