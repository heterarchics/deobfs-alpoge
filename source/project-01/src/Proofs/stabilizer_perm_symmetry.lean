module

public import Proofs.single_term_polynomials
public import Proofs.averaging_flat_weight

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds

def stabilizer_subgroup_entropy_determinant_bounds_2 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) : Subgroup (∀ v, Equiv.Perm (X v)) where
  carrier := {g | ∀ x, T (fun v => g v (x v)) = T x}
  one_mem' _ := rfl
  mul_mem' hg hh x := (hg _).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg fun v => (g v)⁻¹ (x v)).symm

def stabilizer_eval_hom_entropy_determinant_bounds_2 {V : Type} {X : V → Type} (T : (∀ v, X v) → ℚ) (v : V) : stabilizer_subgroup_entropy_determinant_bounds_2 T →* Equiv.Perm (X v) :=
  (Pi.evalMonoidHom _ v).comp (stabilizer_subgroup_entropy_determinant_bounds_2 T).subtype

theorem perm_invariance_of_symmetric_function {V : Type} {X Λ : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    {c : ∀ v, X v → Λ v} {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, Λ v → ℕ} (σ : Equiv.Perm (Fin n))
    (e : Fin n → ∀ v, X v → X v) (hT : ∀ k z, T (fun v => e k v (z v)) = T z) (hc : ∀ k v a, c v (e k v a) = c v a)
    (z : ∀ v, Fin n → X v) : index_var c T n τ (fun v k => e k v (z v (σ k))) = index_var c T n τ z := by
  have fiber_count_indexed (v : V) : homogeneous_independent_count_bound (c v) (fun k => e k v (z v (σ k))) = homogeneous_independent_count_bound (c v) (z v) := by
    rw [← multiset_perm_invariant_entropy_determinant_bounds_2 (c v) (z v) σ]
    exact funext fun _ => multiset_eq_under_morphism fun k => by rw [hc]
  by_cases h : ∀ v, homogeneous_independent_count_bound (c v) (z v) = τ v
  · rw [weighted_count_matches_when_type_matches _ _ h, weighted_count_matches_when_type_matches _ _ fun v => (fiber_count_indexed v).trans (h v), power_sum_product_bound, power_sum_product_bound,
      ← σ.prod_comp univ (fun k => T fun v => z v k) (by simp)]
    exact prod_congr rfl fun k _ => hT k fun v => z v (σ k)
  · rw [weighted_count_zero_when_type_mismatch _ _ h, weighted_count_zero_when_type_mismatch _ _ fun h' => h fun v => (fiber_count_indexed v).symm.trans (h' v)]

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Nat_index_type} {E : Finset ℝ} {j n : ℕ}
  {s : graded_system Nat_index_type ρ κ} {τ : bool_or_finset_sum E → κ ⊕ ρ → ℕ}

def single_coordinate_perm (g : Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (pair_type_definition ρ κ I j) :=
  (Equiv.refl _).prodCongr (g.arrowCongr (Equiv.refl _))

omit [Fintype ρ] [Fintype κ] in
theorem single_coordinate_perm_commutes_with_construction (g : Equiv.Perm (Fin (2 ^ j))) (r : ρ) (i : κ) (ω : evaluation_continuity_factorization I j) (v : bool_or_finset_sum E) :
    single_coordinate_perm g (encode_triple s I E j r i ω v) = encode_triple s I E j r i (g • ω) v := by
  rcases v with (_ | _) | _ <;> rfl

theorem single_coordinate_perm_preserves_aggregate (g : Equiv.Perm (Fin (2 ^ j))) (z : bool_or_finset_sum E → pair_type_definition ρ κ I j) :
    pairing_map s I E j (fun v => single_coordinate_perm g (z v)) = pairing_map s I E j z := by
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun ω => ?_).symm
  have h : z = encode_triple s I E j r i ω ↔ (fun v => single_coordinate_perm g (z v)) = encode_triple s I E j r i (g • ω) := by
    simp only [funext_iff, ← single_coordinate_perm_commutes_with_construction, Equiv.apply_eq_iff_eq]
  by_cases hz : z = encode_triple s I E j r i ω
  · exact (ite_eq_left hz).trans (ite_eq_left (h.1 hz)).symm
  · exact (ite_eq_right hz).trans (ite_eq_right (mt h.2 hz)).symm

def move (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) : Equiv.Perm (Fin n → pair_type_definition ρ κ I j) :=
  (σ.symm.arrowCongr (Equiv.refl _)).trans (Equiv.piCongrRight fun k => single_coordinate_perm (g k))

theorem move_is_in_group (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) :
    (fun _ => move σ g) ∈ stabilizer_subgroup_entropy_determinant_bounds_2 (coeff_sum_abbreviation s I E j n τ) :=
  perm_invariance_of_symmetric_function σ (fun k _ => single_coordinate_perm (g k)) (fun k => single_coordinate_perm_preserves_aggregate (g k)) fun _ _ _ => rfl

omit [Fintype ρ] [Fintype κ] in
theorem move_acts_on_constructed_element (σ : Equiv.Perm (Fin n)) (g : Fin n → Equiv.Perm (Fin (2 ^ j))) (r : Fin n → ρ) (i : Fin n → κ)
    (ω : Fin n → evaluation_continuity_factorization I j) (v : bool_or_finset_sum E) : move σ g (indicator_map s E r i ω v) =
      indicator_map s E (fun k => r (σ k)) (fun k => i (σ k)) (fun k => g k • ω (σ k)) v :=
  funext fun _ => single_coordinate_perm_commutes_with_construction ..

theorem exists_gamma_property (b : Bool) {x x' : bool_or_finset_sum E → Fin n → pair_type_definition ρ κ I j} (hx : coeff_sum_abbreviation s I E j n τ x ≠ 0)
    (hx' : coeff_sum_abbreviation s I E j n τ x' ≠ 0) : ∃ σ g, move σ g (x (.inl b)) = x' (.inl b) := by
  obtain ⟨r, i, ω, ho, rfl⟩ := nonzero_determinant_implies_well_typed hx
  obtain ⟨r', i', ω', ho', rfl⟩ := nonzero_determinant_implies_well_typed hx'
  obtain ⟨σ, hσ⟩ := multiset_eq_implies_perm ((ho.type (.inl b)).trans (ho'.type (.inl b)).symm)
  choose g hg using fun k => MulAction.exists_smul_eq (Equiv.Perm (Fin (2 ^ j))) (ω (σ k)) (ω' k)
  refine ⟨σ, g, (move_acts_on_constructed_element ..).trans (funext fun k => ?_)⟩
  have hk := hσ k
  rcases b with _ | _ <;> simp only [top_index] at hk <;> simp only [indicator_map, encode_triple, hg, hk]

omit [Fintype ρ] [Fintype κ] in
theorem injectivity_of_false_branch_construction {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → evaluation_continuity_factorization I j}
    (h : indicator_map s E r i ω (.inl false) = indicator_map s E r' i' ω' (.inl false)) : i = i' ∧ ω = ω' := by
  simp only [funext_iff, indicator_map, encode_triple, Prod.mk.injEq, Sum.inl.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => evaluation_continuity_factorization.eval_bot_injective (funext (h k).2)⟩

omit [Fintype ρ] [Fintype κ] in
theorem injectivity_of_true_branch_construction {r r' : Fin n → ρ} {i i' : Fin n → κ} {ω ω' : Fin n → evaluation_continuity_factorization I j}
    (h : indicator_map s E r i ω (.inl true) = indicator_map s E r' i' ω' (.inl true)) : r = r' ∧ ω = ω' := by
  simp only [funext_iff, indicator_map, encode_triple, Prod.mk.injEq, Sum.inr.injEq] at h
  exact ⟨funext fun k => (h k).1, funext fun k => evaluation_continuity_factorization.eval_bot_injective (funext (h k).2)⟩

theorem positivity_entropy_determinant_bounds (j : ℕ) : 0 < eval_option_pl_u j := Real.sqrt_pos.2 (by positivity)

theorem as_scaled_product (E : Finset ℝ) (j : ℕ) (L : ℝ) : test_vector E j L = encode_index_to_vector (fun e : E => e * eval_option_pl_u j) L := by
  funext v
  rcases v with (_ | _) | _ <;> rfl

theorem main_bound_with_monotonicity (hmono : ∀ i, Monotone (s.x i)) {M : ℝ} (omega1_relation : 0 ≤ M) (hM : ∀ e ∈ E, 0 ≤ e ∧ e ≤ M)
    (h : coeff_sum_abbreviation s I E j n τ ≠ 0) : symmetric_function_structure (coeff_sum_abbreviation s I E j n τ) (fun e : E => e * eval_option_pl_u j) (M * eval_option_pl_u j)
      (stabilizer_subgroup_entropy_determinant_bounds_2 (coeff_sum_abbreviation s I E j n τ)) (stabilizer_eval_hom_entropy_determinant_bounds_2 _) where
  ne := h
  sc_Y_nonneg_additive_combinatorics_sieve := mul_nonneg omega1_relation (positivity_entropy_determinant_bounds j).le
  range e := ⟨mul_nonneg (hM e e.2).1 (positivity_entropy_determinant_bounds j).le, mul_le_mul_of_nonneg_right (hM e e.2).2 (positivity_entropy_determinant_bounds j).le⟩
  pullback_finite x x' hx hx' ho e := by
    obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    obtain ⟨r', i', ω', -, rfl⟩ := nonzero_determinant_implies_well_typed hx'
    obtain ⟨rfl, rfl⟩ := injectivity_of_false_branch_construction ho
    rfl
  chain x x' hx hx' e e' hee he := by
    obtain ⟨r, i, ω, -, rfl⟩ := nonzero_determinant_implies_well_typed hx
    obtain ⟨r', i', ω', -, rfl⟩ := nonzero_determinant_implies_well_typed hx'
    funext k
    obtain ⟨hi, hl⟩ := Prod.mk.inj (congrFun he k)
    obtain hi : i k = i' k := Sum.inl_injective hi
    rw [← hi] at hl
    simp only [indicator_map, encode_triple, ← hi]
    rw [evaluation_continuity_factorization.eval_monotone_preserves_eq (hmono _ (le_of_mul_le_mul_right hee (positivity_entropy_determinant_bounds j))) hl]
  inv g := g.2
  trans b _ _ hx hx' :=
    let ⟨σ, g, hg⟩ := exists_gamma_property b hx hx'
    ⟨⟨_, move_is_in_group σ g⟩, hg⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.entropy_determinant_bounds
