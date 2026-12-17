module

public import Proofs.basis_coordinate_extraction
public import Proofs.fiber_marginal_submodular

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds

def stabilizer_subgroup_entropy_determinant_bounds_3 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) :
    Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def stabilizer_eval_hom_entropy_determinant_bounds_3 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) :
    stabilizer_subgroup_entropy_determinant_bounds_3 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (stabilizer_subgroup_entropy_determinant_bounds_3 T).subtype

theorem invariant_under_permutation_and_measure_preserving {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ}
    (σ : Equiv.Perm (Fin n)) (e : Fin n → ∀ v, X v → X v)
    (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) :
    color_indicator c T n τ (fun v k => e k v (z v (σ k))) = color_indicator c T n τ z := by
  have hn (v) : min_as_double_indicator_sum (c v) (fun k => e k v (z v (σ k))) = min_as_double_indicator_sum (c v) (z v) :=
    (funext fun _ => multiset_eq_iff_condition fun k => by rw [hc]).trans (multiset_perm_invariant_entropy_determinant_bounds_3 _ (z v) σ)
  by_cases h : ∀ v, min_as_double_indicator_sum (c v) (z v) = τ v
  · rw [weighted_count_matches_when_fiber_equals_type c T fun v => (hn v).trans (h v), weighted_count_matches_when_fiber_equals_type c T h, power_2, power_2]
    simp only [hT]
    exact Equiv.prod_comp σ fun k => T fun v => z v k
  · rw [weighted_count_vanishes_on_fiber_mismatch c T h, weighted_count_vanishes_on_fiber_mismatch c T fun h' => h fun v => (hn v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : zeta_measure_structure Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

def single_coordinate_perm (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (pair_type_definition ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem perm_commutes_with_weighted_construction (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : evaluation_continuity_factorization I j)
    (v : bool_or_finset_sum E) :
    single_coordinate_perm g (step_case_split_with_update s I E j r i ω v) = step_case_split_with_update s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem rational_weight_sum_perm_invariant (g : Equiv.Perm (Fin (2 ^ j))) (z : bool_or_finset_sum E → pair_type_definition ρ κ I j) :
    pairing_map s I E j (fun v => single_coordinate_perm g (z v)) = pairing_map s I E j z := by
  unfold pairing_map
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (MulAction.toPerm (β := evaluation_continuity_factorization I j) g)]
  refine sum_congr rfl fun ω _ => ?_
  classical
  simp only [funext_iff, MulAction.toPerm_apply, ← perm_commutes_with_weighted_construction, Equiv.apply_eq_iff_eq]

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    Equiv.Perm (Fin n → pair_type_definition ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => single_coordinate_perm (g k))

theorem move_in_stabilizer (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ stabilizer_subgroup_entropy_determinant_bounds_3 (coeff_sum_abbreviation s I E j n τ) := fun x =>
  invariant_under_permutation_and_measure_preserving σ (fun k _ => single_coordinate_perm (g k)) (fun k => rational_weight_sum_perm_invariant (g k)) (fun _ _ _ => rfl) x

theorem cylinder_map_move_renames (b : Bool) {x x' : bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j}
    (hx : coeff_sum_abbreviation s I E j n τ x ≠ 0) (hx' : coeff_sum_abbreviation s I E j n τ x' ≠ 0) :
    ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed hx
  obtain ⟨r', i', ω', ho', rfl⟩ := nonzero_determinant_implies_well_typed hx'
  obtain ⟨σ, hσ⟩ := multiset_eq_implies_perm_exists ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, funext fun k => ?_⟩
  have e := hσ k
  show single_coordinate_perm (g k) (step_case_split_with_update s I E j (r (σ k)) (i (σ k)) (ω (σ k)) (.inl b)) = _
  rw [perm_commutes_with_weighted_construction, hg k]
  cases b <;> simp only [top_index, indicator_map, step_case_split_with_update, Sum.inl.injEq, Sum.inr.injEq] at e ⊢ <;> rw [e]

omit [Fintype ρ] [Fintype κ] in
theorem injectivity_of_index_and_weight_in_left_case {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → evaluation_continuity_factorization I j}
    (h : indicator_map s E r i ω (.inl false) = indicator_map s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [indicator_map, step_case_split_with_update, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => evaluation_continuity_factorization.map_bot_injective (h' k).2⟩

omit [Fintype ρ] [Fintype κ] in
theorem injectivity_of_rank_and_weight_in_right_case {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → evaluation_continuity_factorization I j}
    (h : indicator_map s E r i ω (.inl true) = indicator_map s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  have h' := congrFun h
  simp only [indicator_map, step_case_split_with_update, Prod.mk.injEq, Sum.inr.injEq] at h'
  exact ⟨funext fun k => (h' k).1, funext fun k => evaluation_continuity_factorization.map_bot_injective (h' k).2⟩

theorem positivity_entropy_determinant_bounds (j : ℕ) : 0 < log_ratio_expr j := Real.sqrt_pos.2 (by positivity)

theorem scaled_finset_sum_identity (E : Finset ℝ) (j : ℕ) (L : ℝ) :
    test_vector E j L = encode_index_to_vector (fun e : E => e * log_ratio_expr j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem monotone_bound_with_nonzero_condition (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (omega1_relation : 0 ≤ M)
    (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M) (h : coeff_sum_abbreviation s I E j n τ ≠ 0) :
    symmetric_function_structure (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * log_ratio_expr j) (M * log_ratio_expr j)
      (stabilizer_subgroup_entropy_determinant_bounds_3 (coeff_sum_abbreviation s I E j n τ)) (stabilizer_eval_hom_entropy_determinant_bounds_3 _) := by
  have hw := (positivity_entropy_determinant_bounds j).le
  refine ⟨h, mul_nonneg omega1_relation hw, fun e => ⟨mul_nonneg (hM e e.2).1 hw,
    mul_le_mul_of_nonneg_right (hM e e.2).2 hw⟩, ?_, ?_, fun g => g.2, fun b x x' hx hx' => ?_⟩
  · intro x x' hx hx' ho e
    obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    obtain ⟨r', i', ω', -, rfl⟩ := nonzero_determinant_implies_well_typed hx'
    obtain ⟨rfl, rfl⟩ := injectivity_of_index_and_weight_in_left_case ho
    rfl
  · intro x x' hx hx' e e' hee he
    obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    obtain ⟨r', i', ω', -, rfl⟩ := nonzero_determinant_implies_well_typed hx'
    have hle : (e : ℝ) ≤ e' := le_of_mul_le_mul_right hee (positivity_entropy_determinant_bounds j)
    funext k
    have h1 := congrFun he k
    simp only [indicator_map, step_case_split_with_update, Prod.mk.injEq, Sum.inl.injEq] at h1 ⊢
    obtain ⟨hi, hl⟩ := h1
    rw [hi] at hl ⊢
    exact ⟨rfl, evaluation_continuity_factorization.map_eq_preserved_under_le (hmono _ hle) hl⟩
  · obtain ⟨σ, g, e⟩ := cylinder_map_move_renames b hx hx'
    exact ⟨⟨_, move_in_stabilizer σ g⟩, e⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
