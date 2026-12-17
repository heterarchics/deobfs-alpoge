module

public import Proofs.interpolation_inequality
public import Proofs.ultrafilter_limit_bounds_2
public import Proofs.nonempty_solution_fiber
import Proofs.submodule_submodular_approximation
import Proofs.ultrafilter_approximation_rate

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

def rank_adjusted_count {C : Type} (r : finite_generation_bound C Unit) (c₀ : C) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) : ℝ :=
  r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
    r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)

open submodule_valuation_approximation in
theorem rank_adjusted_count_mul_le_kronecker {C C' : Type} {r : finite_generation_bound C Unit} {r' : finite_generation_bound C' Unit} {r₂ : finite_generation_bound (C × C') Unit}
    {c₀ : C} {c_prime : C'}
    (h₀ : r.one_2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1) (h₀' : r'.one_2 ⟨(), 0⟩ ⟨c_prime, 0⟩ = 1)
    (mul : ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C)
      (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2))
          (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r'.N (fun _ => ⟨(), 0⟩) a' v')
    {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] [Fintype ι'] [Fintype ρ']
    [DecidableEq ρ']
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) (a' : ι' → Tag C') (v' : Matrix ρ' ι' ℚ) :
    rank_adjusted_count r c₀ a v * rank_adjusted_count r' c_prime a' v' ≤
      rank_adjusted_count r₂ (c₀, c_prime) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) v v') := by
  obtain ⟨Z⟩ := r₂.nonempty_solution_set_indexed_norm_entropy_fiber
  have hK : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (b : κ → Tag C) w (b' : κ' → Tag C') w',
      submodule_rel_value Z.M.todistance_structure_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) (kron_id Z ⟨(), 0⟩ b w b' w') =
        (r.N (fun _ => ⟨(), 0⟩) b w : ℝ) * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ κ' _ _ b w b' w'
    rw [kron_id, tow_eq_N_construction]
    exact_mod_cast mul b w b' w'
  have hL : ∀ {κ' : Type} [Fintype κ'] (b' : κ' → Tag C') (w' : Matrix ρ' κ' ℚ),
      submodule_rel_value Z.M.todistance_structure_entropy_decomposition_determinant (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩))
        (kron_id Z ⟨(), 0⟩ a v b' w' ⊓
          kron_id Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w') =
        rank_adjusted_count r c₀ a v * r'.N (fun _ => ⟨(), 0⟩) b' w' := by
    intro κ' _ b' w'
    have hT : Z.M.rel (kron_id Z ⟨(), 0⟩ a v b' w' ⊔
        kron_id Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) b' w')
        (matroid_structure_entropy_decomposition_determinant_4.Sub.pow (ρ × ρ') (Z.K ⟨(), 0⟩)) ≠ ∞ := by
      rw [kronecker_sup_left_decomposition]; exact rel_finite_construction _ _ _ _
    rw [submodular_identity_K_function hT (kronecker_pow_lower_bound _ _ _ _ _ _) (kronecker_pow_lower_bound _ _ _ _ _ _) le_sup_left
      le_sup_right, kronecker_sup_left_decomposition, hK, hK, hK, N_constant_cardinality r, h₀, rank_adjusted_count]
    ring
  have hd : kron_id Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨c_prime, 0⟩)
      (1 : Matrix ρ' ρ' ℚ) =
      matrix_image Z ⟨(), 0⟩ (fun _ : ρ × ρ' => ⟨(c₀, c_prime), 0⟩)
        (1 : Matrix (ρ × ρ') (ρ × ρ') ℚ) := by
    simp [kron_id, Tag.mul, Matrix.one_kronecker_one]
  have hd_one_one := hK (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨c_prime, 0⟩)
    (1 : Matrix ρ' ρ' ℚ)
  rw [hd, tow_eq_N_construction, N_constant_cardinality r, N_constant_cardinality r', h₀, h₀'] at hd_one_one
  have h4 := submodular_inequality_four_elements (M := Z.M.todistance_structure_entropy_decomposition_determinant) (kronecker_pow_lower_bound Z ⟨(), 0⟩ a v a' v')
    (kronecker_pow_lower_bound Z ⟨(), 0⟩ a v (fun _ : ρ' => ⟨c_prime, 0⟩) (1 : Matrix ρ' ρ' ℚ))
    (kronecker_pow_lower_bound Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) a' v')
    (kronecker_pow_lower_bound Z ⟨(), 0⟩ (fun _ : ρ => ⟨c₀, 0⟩) (1 : Matrix ρ ρ ℚ) (fun _ : ρ' => ⟨c_prime, 0⟩) 1)
    (by rw [kronecker_sup_right_decomposition, kronecker_sup_right_decomposition, kronecker_sup_left_decomposition]; exact rel_finite_construction _ _ _ _)
  rw [hL, hL, kronecker_sup_right_decomposition, kronecker_sup_right_decomposition, hL, hd, kron_id, tow_inf_inclusion_exclusion, hd_one_one, N_constant_cardinality r', h₀'] at h4
  simp only [rank_adjusted_count, Fintype.card_prod, Nat.cast_mul] at h4 ⊢
  linarith

section powers
variable {F : Flat} (hF : F.diophantine_approximation_main_3) {S : Type} {𝒱 : Ultrafilter S} {l : ℝ} (h0 : 0 < l) (h1 : l < 1)
include hF h0 h1

private theorem rank_adjusted_count_power_bound (k : ℕ) : ∀ {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, weighted_family (𝒜 σ)}
    {c₀ : C} {r : finite_generation_bound C Unit}, submodule_valuation_approximation.main_construction_data_additive_combinatorics_sieve F 𝒱 u c₀ r → ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ), l * rank_adjusted_count r c₀ a v ^ 2 ^ k ≤
      (r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v : ℝ) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    simpa [rank_adjusted_count] using W.norm_scaling_inequality hF h0 h1 a v
  | succ k ih =>
    intro C 𝒜 _ u c₀ r W ι ρ _ _ _ a v
    obtain ⟨r₂, W₂, hmul⟩ := W.exists_induced_product_hom hF
    have hα := rank_adjusted_count_mul_le_kronecker W.ev_z_ratio_formula W.ev_z_ratio_formula hmul a v a v
    have h := ih W₂ (fun i : ι × ι => (a i.1).mul (a i.2)) (Matrix.kroneckerMap (· * ·) v v)
    rw [pow_succ', pow_mul, pow_mul]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (by rw [sq]; exact hα) _)
      h0.le).trans (h.trans_eq ?_)
    rw [sq, ← NNReal.coe_mul, ← hmul]
    congr 3
    ext i <;> simp [Tag.mul, mul_add]

private theorem rank_adjusted_count_le_n_evaluation {C : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    {u : C → ∀ σ, weighted_family (𝒜 σ)} {c₀ : C}
    {r : finite_generation_bound C Unit} (W : submodule_valuation_approximation.main_construction_data_additive_combinatorics_sieve F 𝒱 u c₀ r) {ι ρ : Type} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    rank_adjusted_count r c₀ a v ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  by_contra! hlt
  have hα := (NNReal.coe_nonneg _).trans_lt hlt
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (NNReal.coe_nonneg _) hα.le) ((div_lt_one hα).2 hlt)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))).eventually
    (gt_mem_nhds h0)).exists
  simp only [Function.comp_apply, div_pow] at hk
  rw [div_lt_iff₀ (pow_pos hα _)] at hk
  linarith [rank_adjusted_count_power_bound hF h0 h1 k W a v]
end powers

theorem n_evaluation_expansion_formula {F : Flat} (hF : F.diophantine_approximation_main_3) {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type}
    [∀ σ, Fintype (𝒜 σ)]
    (hA : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)) {u : C → ∀ σ, weighted_family (𝒜 σ)}
    (hu : uniformly_bounded_family (𝒱 : Filter S) u)
    (hb : uniform_bounded_ratio F (𝒱 : Filter S) u fun (_ : Unit) σ => weighted_family.pair_bounded (𝒜 σ)) {c₀ : C}
    (h₀ : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).witt_vector_construction) {r : finite_generation_bound C Unit}
    (hr : asymptotic_convergence_condition F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilter_prod big_theorem 𝒱 : Filter (ℕ × S)) 1 (indexed_family_evaluation u)
      (fun _ z => weighted_family.pair_bounded (𝒜 z.2)) r) (hc : ∀ c, r.column_monotone_in_tag c c₀)
    {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ := by
  have W : submodule_valuation_approximation.main_construction_data_additive_combinatorics_sieve F 𝒱 u c₀ r := ⟨hA, hu, hb, h₀, hr⟩
  have hle := submodule_valuation_approximation.N_subadditivity_with_padding r ⟨(), 0⟩ hc a v h0
  have key (l : ℝ) (hl : l ∈ Set.Ioo (0 : ℝ) 1) :=
    rank_adjusted_count_le_n_evaluation hF hl.1 hl.2 W (fun i => (⟨a i, c⟩ : Tag C)) v
  have hN := W.N_scales_by_exp hF (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) a v
  generalize (r.N (fun _ : ρ => (⟨(), 0⟩ : Tag Unit)) (fun i => (⟨a i, 0⟩ : Tag C)) v : ℝ) = triangular_action_conditions
    at hN hle ⊢
  simp only [rank_adjusted_count, hN] at key
  rw [hN, submodule_valuation_approximation.N_constant_cardinality, W.ev_z_ratio_formula, mul_one] at hle
  have hlim : Tendsto (fun l : ℝ => Real.exp (l * c) * triangular_action_conditions) (𝓝[>] 0) (𝓝 triangular_action_conditions) := by
    simpa using ((by fun_prop : Continuous fun l : ℝ => Real.exp (l * c) * triangular_action_conditions).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) key)
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
