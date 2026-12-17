module
public import Proofs.field_sieve_approximation_2
public import Proofs.cone_module_rational_approx
public import Proofs.cone_module_approximation
public import Proofs.bounded_coefficient_cond
import Proofs.finset_sum_pairing_identities
import Proofs.independent_family_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction.mono {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → saturation_set → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.approximation_bound_condition_field_sieve_construction ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.approximation_bound_condition_field_sieve_construction ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.mono {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → saturation_set → 𝓞 L} {B B' e e' : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.approximation_with_fixed_radius ω S n a V B' e' := by
  exact additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_bound_condition_field_sieve_construction.mono (w := w) h le_rfl hB he

theorem main_construction_data_additive_combinatorics_sieve.trivial_field_galois_approximation (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → saturation_set → 𝓞 L) :
    w.approximation_with_fixed_radius ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.integrable_zero_2 ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have hz : w.omega_is_good.cone_module_from_family P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.omega_is_good.zero_rational_approximation_construction P h7 hE.1
  rw [hz]
  show p_adic_norm_formula (w.truncated_composition_in_kernel P 0) ≤ 0
  unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
  split_ifs with hSp
  · rw [(w.map_preserves_lattice_configuration_box_element_3 _ 0).2, norm_zero_normed_cone_structure_3]
  · rw [norm_zero_normed_cone_structure_3]

private theorem inverse_transfer (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → saturation_set → ZMod ((P : ℕ) ^ n)} {V : σ → saturation_set → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : equiv_relabeling_as_monodromy_matrix)
    (h : w.valid_modular_assignment P n τ E fun α => loc_action g (V α)) : w.valid_modular_assignment P n τ (fun α => loc_action g⁻¹ (E α)) V := by
  refine ⟨h.1.loc_action g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.gamma_existence_2 P n (loc_action g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := (hV α).loc_action g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : loc_action g (V α) o = loc_action g (V α) o' :=
      left_kernel_of_one_minus_eps fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => loc_action g⁻¹ (E α) o ≠ w.gamma_existence_2 P n (V α o)) =
      loc_action g⁻¹ (fun o => E α o ≠ w.gamma_existence_2 P n (loc_action g (V α) o)) := by
    conv_lhs => rw [← independent_family_measure.rename_involutive g⁻¹ (V α), inv_inv]
    rfl
  rw [e, prob_action_invariant g⁻¹ hA]
  exact h.2 α

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.move {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hω : w.monotone_predicate_le ω) {V : σ → saturation_set → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a V B e) (g : equiv_relabeling_as_monodromy_matrix) : w.approximation_with_fixed_radius ω S n a (fun α => loc_action g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.map_submodule_by_linear g y, f, hy.map_submodule_by_linear g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.multiplicative_submultiplicative := hω hP
  have h_k_exists_3 := inverse_transfer w hV g hE
  have hm : g • w.omega_is_good.cone_module_from_family P n (a P) (fun α => loc_action g⁻¹ (E α)) = w.omega_is_good.cone_module_from_family P n (a P) E := by
    rw [w.omega_is_good.group_action_rational_approximation_construction P (ω.prime_lower_bound_2 P hP) (hst.1 P hP).1 g h_k_exists_3.1]
    simp only [independent_family_measure.rename_involutive]
  have hr : w.truncated_composition_in_kernel P (w.W.map_submodule_by_linear g y) = g • w.truncated_composition_in_kernel P y := by
    unfold main_construction_data_additive_combinatorics_sieve.truncated_composition_in_kernel
    rw [dif_pos hSp, dif_pos hSp, masking_structure.restriction_commutes_with_map]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ h_k_exists_3)

theorem main_construction_data_additive_combinatorics_sieve.from_field_galois_approximation {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) (hω : w.monotone_predicate_le ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → saturation_set → uniform_ball w.D (q α)} (hX : proper_analytic_action_data fun o α => X α o) {B e : ℝ}
    (h : w.approximation_with_fixed_radius ω S n a (fun α => w.twisted_module_map β (X α)) B e) : w.compatibility_condition_extension_data_boundedness ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := proper_analytic_action_data.conj hX hX'
  have hV : ∀ α, Loc (w.twisted_module_map β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show inv_apply_2 (w.ext_galois_basis β) (X α o) = inv_apply_2 (w.ext_galois_basis β) (X α o')
      rw [h']⟩
  have key := main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.move hst hω hV h g
  have e : (fun α o => inv_apply_2 (w.ext_galois_basis β) (X' α o)) = fun α => loc_action g (w.twisted_module_map β (X α)) := by
    funext α
    have hx : X' α = fun o => (loc_action g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.indep_family_reindex {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a) {V : σ → saturation_set → 𝓞 L} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.approximation_with_fixed_radius ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P hP
  have h_disjoint_surj_3 : w.valid_modular_assignment P n (delta_i S) (fun α => E (eq α)) V :=
    ⟨proper_analytic_action_data.indep_family_reindex hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.omega_is_good.cone_module_from_family P n (a P ∘ eq.symm) E = w.omega_is_good.cone_module_from_family P n (a P) fun α => E (eq α) := by
    rw [w.omega_is_good.unfold_core P h7, w.omega_is_good.unfold_core P h7]
    congr 1
    obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := (w.omega_is_good.sys P h7).existence_orthogonal_cone_family (E := fun α o => E α o) hE.1
    have hu : ∀ α', mollifier_function_construction (w.omega_is_good.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.cone_construction_forms_cone _ ((hst.1 P hP).1 _))
    unfold Cone.cone_module_from_family
    rw [← Finset.map_univ_equiv eq, convex_set_exists.sum_embedding_map eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ h_disjoint_surj_3

theorem main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.scaling {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (h_s1_le_s_2 : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → saturation_set → 𝓞 L} {B e : ℝ} (h : w.approximation_with_fixed_radius ω S₁ n a V B e) :
    w.approximation_with_fixed_radius ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : delta_i S ≤ delta_i S₁ := by
    unfold delta_i
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) h_s1_le_s_2
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 h_s1_le_s_2 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end additive_combinatorics_sieve.Field.field_galois_approximation
