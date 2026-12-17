import Proofs.derivation_filtration
import Proofs.ring_hom_equivalence
set_option autoImplicit false

namespace derivation_approximation_framework.valuation_transfer_reindexing
open IntermediateField Set transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J reduction_valuation_roth Submodule derivation_approximation_framework.dvr_transcendence_basis_embedding.matrix_reduction_relation
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
section
variable {k R σ σ' : Type} [Field k] [Field R] [Algebra k R] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {p : ℕ} {u : σ → R} {C : R →+ R}
theorem gen_well_defined_on_span (ε : σ' ≃ σ) {g : R} (h : ∃ h : (σ → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, u i ^ (α i).1) :
    ∃ h : (σ' → Fin p) → R, g = ∑ α, h α ^ p * ∏ i, (u ∘ ε) i ^ (α i).1 := by
  obtain ⟨h, rfl⟩ := h
  refine ⟨fun α => h (α ∘ ε.symm), (Fintype.sum_equiv (ε.arrowCongr (Equiv.refl _)) _ _ fun α => ?_).symm⟩
  exact congrArg₂ _ rfl (Fintype.prod_equiv ε _ _ fun i => by simp)
omit [DecidableEq σ] [DecidableEq σ'] in
theorem monomial_C_invariance_under_equiv (ε : σ' ≃ σ) (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (α : σ' → Fin p) :
    C (∏ i, (u ∘ ε) i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0 := by
  rw [Fintype.prod_equiv ε _ (fun i => u i ^ ((α ∘ ε.symm) i).1) fun i => by simp, mon]
  exact if_congr (ε.symm.forall_congr_right (q := fun i => (α i).1 + 1 = p)) rfl rfl
theorem mono (root_of_mapped_polynomial : ∀ c : k, ∃ d, d ^ p = c) (lin : ∀ a b, C (a ^ p * b) = a * C b)
    (mon : ∀ α : σ → Fin p, C (∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = p then 1 else 0) (p0 : 0 < p) {u' : σ → R} (u0 : ∀ i, u i * u' i = 1)
    {T : Finset (σ →₀ ℕ)} (c : (σ →₀ ℕ) → k) {γ : σ →₀ ℕ} (hγ : γ ∈ T) (c1 : c γ = 1) (l : ∀ α ∈ T, ∀ i, α i < p) :
    C ((∏ i, u i) ^ p * (∑ α ∈ T, algebraMap k R (c α) * ∏ i, u i ^ α i) * ∏ i, u' i ^ (γ i + 1)) = 1 := by
  have e : ∀ α : σ →₀ ℕ, (∏ i, u i) ^ p * (algebraMap k R (c α) * ∏ i, u i ^ α i) * ∏ i, u' i ^ (γ i + 1) =
      algebraMap k R (c α) * ∏ i, u i ^ (α i + (p - (γ i + 1))) := fun α => by
    rw [mul_left_comm, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show γ i + 1 ≤ p from l γ hγ i)
    have h : u i ^ (γ i + 1) * u' i ^ (γ i + 1) = 1 := by rw [← mul_pow, u0, one_pow]
    rw [Nat.add_sub_cancel_left]
    linear_combination (u i ^ (α i + m)) * h
  have f : ∀ (d : k) (n : σ → ℕ), C (algebraMap k R (d ^ p) * ∏ i, u i ^ n i) =
      (algebraMap k R d * ∏ i, u i ^ (n i / p)) * if ∀ i, n i % p + 1 = p then 1 else 0 := fun d n => by
    rw [← mon fun i => ⟨n i % p, Nat.mod_lt _ p0⟩, ← lin, mul_pow, map_pow, mul_assoc, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    simp only [← pow_mul, ← pow_add, Nat.div_add_mod']
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, Finset.sum_eq_single_of_mem γ hγ fun α hα n => ?_]
  · rw [e, c1, map_one, one_mul]
    exact (mon fun i => ⟨γ i + (p - (γ i + 1)), by have := l γ hγ i; omega⟩).trans (if_pos fun i => by have := l γ hγ i; dsimp only; omega)
  obtain ⟨d, hd⟩ := root_of_mapped_polynomial (c α)
  rw [e, ← hd, f, if_neg fun h => n (Finsupp.ext fun i => ?_), mul_zero]
  have h1 := h i
  have h2 := l γ hγ i
  have h3 := l α hα i
  rcases lt_or_ge (α i + (p - (γ i + 1))) p with a | a
  · rw [Nat.mod_eq_of_lt a] at h1; omega
  · rw [Nat.mod_eq_sub_mod a, Nat.mod_eq_of_lt (by omega)] at h1; omega
end

def box_eqv (β σ : Type) : {j : Option β ⊕ σ // j ≠ .inl none} ≃ β ⊕ σ where
  toFun
    | ⟨.inl (some b), _⟩ => .inl b
    | ⟨.inl none, h⟩ => (h rfl).elim
    | ⟨.inr a, _⟩ => .inr a
  invFun := Sum.elim (fun b => ⟨.inl (some b), by simp⟩) fun a => ⟨.inr a, by simp⟩
  left_inv
    | ⟨.inl (some _), _⟩ => rfl
    | ⟨.inl none, h⟩ => (h rfl).elim
    | ⟨.inr _, _⟩ => rfl
  right_inv := by rintro (b | a) <;> rfl

def main_transfer_statement_valuation_transfer_reindexing : Prop := ∀ (L S σ σ' : Type) [Field L] [Field S] [Algebra dual_algebraic_closure_Q L] [Algebra dual_algebraic_closure_Q S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
  (O : ValuationSubring L) (φ : O →+* S) (i : σ) (ε : {j // j ≠ i} ≃ σ') (u : σ → L) E (w : σ' → S) Δ, Function.Surjective φ → IsLocalHom φ →
  (∀ c : dual_algebraic_closure_Q, reduction_structure_residue_map_module_structure φ (algebraMap dual_algebraic_closure_Q L c) (algebraMap dual_algebraic_closure_Q S c)) → tangent_space_structure (k := dual_algebraic_closure_Q) u E → transcendence_basis_special_element dual_algebraic_closure_Q O u i → proper_analytic_action_data O (u i) → (∀ j, reduction_structure_residue_map_module_structure φ (u j.1) (w (ε j))) → tangent_space_structure (k := dual_algebraic_closure_Q) w Δ →
  ∀ (v : σ' → S) (P : MvPolynomial σ' dual_algebraic_closure_Q) A n r g η, wronskian_2x2 Δ v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, reduction_structure_residue_map_module_structure φ g ((A * ∏ i, v i) ^ n) →
    reduction_structure_residue_map_module_structure φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * wronskian_2x2 Δ v) → ∃ m, reduction_structure_residue_map_module_structure φ (u i * m) (A * wronskian_2x2 Δ v) ∧
    ∀ U, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q U → ∀ a, ∀ β ≠ (0 : L), tale_point_data E U (n * a) g (U.valuation β ^ n) → tale_point_data E U (r * a + 1) η (U.valuation β ^ r) → tale_point_data E U (a + 1) m (U.valuation β)

theorem main_theorem_assembly_valuation_transfer_reindexing (main_result_6_2 : derivation_approximation_framework.dense_implies_nonempty_extension) (height_function_diameter_properties_from_analyticity : derivation_approximation_framework.height_function_diameter_properties_derivation_approximation_framework) (rel : derivation_approximation_framework.poly_property_implication) (log : derivation_approximation_framework.godel_class_exists) (local_hom_preserves_valuation : main_transfer_statement_valuation_transfer_reindexing) : derivation_approximation_framework.filtration_from_valuation_bound := by
  intro Ω L S β σ _ _ _ _ _ _ _ _ _ _ _ _ O φ t y D s y' Δ fg _ f adjugate_times_eval un coeff_map_sum lo cs hs hy f' F ι _ _ _ x hF
  have := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q Ω).injective
  have fiber_over_set : ∀ U : ValuationSubring L, derivation_on_ideal_derivation_extension_algebraic Ω U → derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q U := fun U d => ⟨d.1, fun c => IsScalarTower.algebraMap_apply dual_algebraic_closure_Q Ω L c ▸ d.2 _⟩
  obtain ⟨E, lift_to_zmod_p_pow⟩ := (main_result_6_2 dual_algebraic_closure_Q L fg _ _ adjugate_times_eval.1).1.exists
  obtain ⟨r1, r2⟩ := rel dual_algebraic_closure_Q Ω L _ σ _ E D .inr lift_to_zmod_p_pow f (Sum.forall.2 ⟨fun j _ => ⟨_, rfl⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  have hw : ∀ j, reduction_structure_residue_map_module_structure φ (Sum.elim (algebraMap Ω L ∘ t) y j.1) (Sum.elim s y' (box_eqv β σ j)) := (box_eqv β σ).symm.forall_congr_right.1 (Sum.forall.2 ⟨hs, hy⟩)
  have r_log_bound := (log dual_algebraic_closure_Q L fg _ _ E lift_to_zmod_p_pow O _ _ E adjugate_times_eval un ((Function.update_eq_self (.inl none) (Sum.elim (algebraMap Ω L ∘ t) y)).symm ▸ lift_to_zmod_p_pow)).2 S φ
    (Sum.elim s y' ∘ box_eqv β σ) (Δ ∘ box_eqv β σ) lo cs hw ⟨f'.fg, (isTranscendenceBasis_equiv _).2 f'.tb, fun a b =>
      (f'.dual _ _).trans (if_congr (box_eqv β σ).injective.eq_iff rfl rfl)⟩
  refine ⟨fun w c => ⟨⟨⟨project_x φ {g | full_data_transcendence_bounded_freeness D w (fun O' => ht (fun i => (x i : L)) O' ^ c) g}, ?_⟩, 0,
    fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩, ⟨⟨⟨1, fun U _ => ⟨0, fun _ => zero_mem U, by simp⟩, map_one φ⟩,
      fun i => ⟨x i, fun U _ => ⟨0, fun _ => zero_mem U, ?_⟩, rfl⟩⟩, fun w c w' c' => mul_le.2 ?_, fun w c g H => ?_, ?_⟩, fun _ _ => rfl⟩
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((height_function_diameter_properties_from_analyticity Ω L f.fg σ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    obtain ⟨a', ⟨o, ho⟩, e⟩ := hF ⟨a, rfl⟩
    exact ⟨a' * b, fun U d => bound_integral_scaling (q U d) (ho ▸ d.2 o), by rw [map_mul, e, Algebra.smul_def]⟩
  · rw [pow_zero, mul_one]
    exact (le_max_of_le_right (Finset.le_sup (f := fun i => U.valuation (x i : L)) (Finset.mem_univ i))).trans_eq (pow_one _).symm
  · rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    refine ⟨a * b, fun U d => ?_, map_mul φ a b⟩
    have := ((height_function_diameter_properties_from_analyticity Ω L f.fg σ y D f U d).2.2 _ _ _ (p U d)).2.1 _ _ _ (q U d)
    rwa [← pow_add] at this
  · choose a G e using H
    have relation_to_sigma_equivariant_maps_and_constructible_functions_2 : reduction_structure_residue_map_module_structure φ (wronskian_divisibility_by_gcd (D ·) fun o => (a o).1) (wronskian_divisibility_by_gcd (Δ <| .inr ·) g) := reduction_structure_residue_map_module_structure.det (Option.forall.2 ⟨fun o => ⟨_, e o⟩, fun b o =>
      show reduction_structure_residue_map_module_structure φ (D b (a o).1) (Δ (.inr b) (g o)) from r1 b (a o).1 ▸ e o ▸ r_log_bound ((box_eqv β σ).symm (.inr b)) (a o)⟩)
    refine ⟨⟨_, relation_to_sigma_equivariant_maps_and_constructible_functions_2.1⟩, fun U d => ?_, relation_to_sigma_equivariant_maps_and_constructible_functions_2.2⟩
    have := bound_wronskian height_function_diameter_properties_from_analyticity f d fun o => G o U d
    rwa [← pow_mul'] at this
  · rintro v P g n r w c ring_int_embedding n0 fin_n_vector γ hγ ⟨a, p, a_prime_decomposition⟩ ⟨b, q, b_prime_decomposition⟩
    obtain ⟨m, hm, am⟩ := local_hom_preserves_valuation L S _ _ O φ _ (box_eqv β σ) _ E _ Δ coeff_map_sum lo cs lift_to_zmod_p_pow adjugate_times_eval un hw f' v P g n r a (algebraMap Ω L (t none)⁻¹ * b) ring_int_embedding n0 fin_n_vector γ hγ ⟨_, a_prime_decomposition⟩
      (show reduction_structure_residue_map_module_structure φ (algebraMap Ω L (t none) * _) _ by rw [map_inv₀, mul_inv_cancel_left₀ un.1]; exact ⟨_, b_prime_decomposition⟩)
    refine ⟨⟨_, hm.1⟩, fun U d => ?_, hm.2⟩
    obtain ⟨δ, hδ⟩ := U.valuation_surjective (ht (fun i => (x i : L)) U ^ c)
    have A := am U (fiber_over_set U d) w δ ((Valuation.ne_zero_iff _).1 (hδ.trans_ne (pow_ne_zero c (one_pos.trans_le (le_max_left _ _)).ne')))
    rw [r2 U d, r2 U d, r2 U d, hδ, ← pow_mul', ← pow_mul'] at A
    exact bound_integral_scaling (A (p U d) (bound_integral_scaling (q U d) (d.2 _))) (d.2 (t none))
end derivation_approximation_framework.valuation_transfer_reindexing
