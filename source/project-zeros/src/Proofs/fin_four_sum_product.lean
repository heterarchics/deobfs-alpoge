module

public import Proofs.local_consistency_domain
public import Proofs.approximation_circuit_encoding
public import Proofs.bounded_approximation_arrays_7

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable {V K : Type} [CommRing K]

def curry_indexed_module (row : Bool) (a b : Bool → V) : Fin 4 → V :=
  ![a true, cond row b a false, b true, cond row a b false]

lemma prod_decomposition_by_row (row : Bool) (f : Fin 4 → K) : ∏ v, f v = ∏ sd, ∏ b, f (four_element_index row sd b) := by
  cases row <;> simp [Fin.prod_univ_four, Fintype.prod_bool, four_element_index] <;> ring

def tensor_balance_indicator (row : Bool) (cut int : Bool → V) : Fin 4 → V :=
  cond row ![cut false, cut true, int false, int true] ![int false, int true, cut false, cut true]
lemma cut_int_vector_index_evaluation (row sd b c : Bool) (cut int : Bool → V) :
    tensor_balance_indicator row cut int (branch_index_selector (four_element_index row sd b) c) = if c = row then int sd else cut (b == sd) := by
  cases row <;> cases sd <;> cases b <;> cases c <;> rfl
lemma sum_decomposition_by_row [Fintype V] (row : Bool) (f : (Fin 4 → V) → K) :
    ∑ u, f u = ∑ cut, ∑ int, f (tensor_balance_indicator row cut int) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_bijective (fun p : (Bool → V) × (Bool → V) => tensor_balance_indicator row p.1 p.2) ?_ _ _
    fun _ => rfl).symm
  refine Function.bijective_iff_has_inverse.2
    ⟨fun u => (fun b => u (cond row (cond b 1 0) (cond b 3 2)),
    fun b => u (cond row (cond b 3 2) (cond b 1 0))), fun p => ?_, fun u => ?_⟩
  · cases row <;> ext b <;> cases b <;> rfl
  · funext i; fin_cases i <;> cases row <;> rfl

lemma sum_reindex_option_pair {A B : Type} [Fintype V] [Fintype A] [Fintype B]
    (f : V → (A → B → V) → K) :
    ∑ θ, ∑ u, f θ u = ∑ z : Option (A × B) → V, f (z none) fun a b => z (some (a, b)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun p o => o.elim p.1 fun q => p.2 q.1 q.2,
    fun z => (z none, fun a b => z (some (a, b))), fun _ => rfl,
    fun z => funext fun o => by cases o <;> rfl⟩ _ _ fun _ => rfl

lemma sum_reindex_via_bijection {O M : Type} [Fintype O] [Fintype M] [Fintype V] [Zero V] (dual_anticommuting_system : O → Prop)
    (h : card {o // dual_anticommuting_system o} = card M) : ∃ sieve_map_definition : O → Option M, ∀ f : (O → V) → K,
      (∀ z, f z ≠ 0 → ∀ o, ¬ dual_anticommuting_system o → z o = 0) →
        ∑ z, f z = ∑ θ : M → V, f fun o => (sieve_map_definition o).elim 0 θ := by
  let e := Fintype.equivOfCardEq h
  let sieve_map_definition : O → Option M := fun o => if hc : dual_anticommuting_system o then some (e ⟨o, hc⟩) else none
  refine ⟨sieve_map_definition, fun f hf => Eq.symm (Fintype.sum_of_injective (fun θ o => (sieve_map_definition o).elim 0 θ)
    (fun θ θ' hθ => funext fun m => by simpa [sieve_map_definition, (e.symm m).2] using congrFun hθ (e.symm m))
    _ f (fun z hz => ?_) fun _ => rfl)⟩
  by_contra h0
  refine hz ⟨fun m => z (e.symm m), funext fun o => ?_⟩
  by_cases hc : dual_anticommuting_system o
  · simp [sieve_map_definition, hc]
  · simp [sieve_map_definition, hc, hf z h0 o hc]

lemma prod_sum_swap_disjoint_support {C : Type} [Fintype C] [Fintype V] [Nonempty V] (Φ : C → V → K)
    (h : ∀ c c' v v', Φ c v ≠ 0 → Φ c' v' ≠ 0 → c = c') :
    ∏ v, ∑ c, Φ c v = ∑ c, ∏ v, Φ c v := by
  by_cases hz : ∃ c v, Φ c v ≠ 0
  · obtain ⟨c₀, v₀, h₀⟩ := hz
    have hc (c v) (hc : c ≠ c₀) : Φ c v = 0 := by_contra fun h' => hc (h c c₀ v v₀ h' h₀)
    rw [Fintype.sum_eq_single c₀ fun c hc' => prod_eq_zero (mem_univ v₀) (hc c v₀ hc')]
    exact prod_congr rfl fun v _ => Fintype.sum_eq_single c₀ fun c => hc c v
  · push_neg at hz
    simp [hz, zero_pow, Fintype.card_ne_zero]
end

variable [Val] {D j l s : ℕ} {M : Type} [Fintype M] {row : Bool}
  {ψ : (Fin 4 → Fin 4 → polynomial_function l) → valuation_and_derivative_properties}

def multilinear_decomposition_property (D j s : ℕ) (row : Bool) (M : Type) [Fintype M] (ψ : (Fin 4 → Fin 4 → polynomial_function l) → valuation_and_derivative_properties) :
    Prop :=
  ∃ B : Bool → (Bool × Fin 4 ⊕ M → polynomial_function l) → valuation_and_derivative_properties, (∀ sd, bounded_approximation_property D j s (B sd)) ∧
    ∀ x, ψ x = ∑ θ, ∏ sd, B sd (Sum.elim (fun p => x (four_element_index row sd p.1) p.2) θ)

lemma multilinear_decomposition_property.mono {s' : ℕ} (h : multilinear_decomposition_property D j s row M ψ) (hs : s ≤ s') : multilinear_decomposition_property D j s' row M ψ := by
  obtain ⟨B, hB, hψ⟩ := h
  exact ⟨B, fun sd => (hB sd).mono hs, hψ⟩

lemma multilinear_decomposition_property.multivariate_eval (h : multilinear_decomposition_property D j s row M ψ) :
    bounded_approximation_property D j (card M * 2 ^ l + 2 * s) fun a : Fin 4 × Fin 4 → polynomial_function l =>
      ψ fun v t => a (v, t) := by
  obtain ⟨B, hB, hψ⟩ := h
  refine ((bounded_approximation_property.marginalize (B := M) (bounded_approximation_property.prod_finite (J := Bool) fun sd => (hB sd).comp
    (t := fun y : Fin 4 × Fin 4 ⊕ M → polynomial_function l =>
      Sum.elim (fun p => y (.inl (four_element_index row sd p.1, p.2))) fun m => y (.inr m))
    fun i => ?_)).mono (by simp)).congr fun a => hψ _
  rcases i with p | m <;> exact is_projection.block_to_move _

lemma multilinear_decomposition_property.decomposition_from (h : bounded_approximation_property D j s fun a : Fin 4 × Fin 4 → polynomial_function l => ψ fun v t => a (v, t))
    (hM : card M = 8) :
    multilinear_decomposition_property D j (s + 8 * 2 ^ l) row M ψ := by
  let q : Bool × Fin 4 ≃ M := Fintype.equivOfCardEq (by simp [hM])
  refine ⟨fun sd y => cond sd (of_submodule (∀ m, y (.inr m) = y (.inl (q.symm m))))
      (ψ (curry_indexed_module row (fun b t => y (.inl (b, t))) fun b t => y (.inr (q (b, t))))),
    fun sd => ?_, fun x => ?_⟩
  · cases sd
    · refine (h.comp (t := fun (y : Bool × Fin 4 ⊕ M → polynomial_function l) p =>
        curry_indexed_module row (fun b t => y (.inl (b, t))) (fun b t => y (.inr (q (b, t)))) p.1 p.2)
        fun i => ?_).mono (by omega)
      rcases i with ⟨v, t⟩
      fin_cases v <;> cases row <;> exact is_projection.block_to_move _
    · exact (bounded_approximation_property.eq _ _).mono (by simp [hM])
  · simp [of_submodule, ← funext_iff]
    exact congrArg ψ (by funext v; fin_cases v <;> cases row <;> rfl)

abbrev option_fin4_bool_fin5 := Option (Fin 4 ⊕ Bool × Fin 5)
def option_elim_selector {W : Type} (θ : W) (x : Fin 4 → W) (u : Bool → Fin 5 → W) : option_fin4_bool_fin5 → W :=
  fun o => o.elim θ (Sum.elim x fun p => u p.1 p.2)
def decomposable_sum_product_formula (B : Fin 4 → (option_fin4_bool_fin5 → polynomial_function l) → valuation_and_derivative_properties) (x : Fin 4 → Fin 4 → polynomial_function l) : valuation_and_derivative_properties :=
  ∑ θ, ∑ u : Fin 4 → Fin 5 → polynomial_function l, ∏ v, B v (option_elim_selector θ (x v) fun c => u (branch_index_selector v c))

def lifted_weight_fn (B : Fin 4 → (option_fin4_bool_fin5 → polynomial_function l) → valuation_and_derivative_properties) (row sd : Bool) (x : Bool × Fin 4 → polynomial_function l)
    (z : Option (Bool × Fin 5) → polynomial_function l) : valuation_and_derivative_properties :=
  ∑ i : Fin 5 → polynomial_function l, ∏ b, B (four_element_index row sd b)
    (option_elim_selector (z none) (fun t => x (b, t)) fun c => if c = row then i else fun q => z (some (b == sd, q)))

variable {B : Fin 4 → (option_fin4_bool_fin5 → polynomial_function l) → valuation_and_derivative_properties}

omit [Val] in
lemma sum_expansion_bounded_approximation_arrays (row : Bool) (x : Fin 4 → Fin 4 → polynomial_function l) :
    decomposable_sum_product_formula B x = ∑ z, ∏ sd, lifted_weight_fn B row sd (fun p => x (four_element_index row sd p.1) p.2) z := by
  simp only [decomposable_sum_product_formula, lifted_weight_fn, Fintype.prod_sum]
  simp_rw [sum_decomposition_by_row row, prod_decomposition_by_row row, cut_int_vector_index_evaluation]
  rw [sum_reindex_option_pair]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => ?_
  exact Finset.sum_congr (by congr!) fun _ _ => rfl

lemma via_bounded_approximation_arrays (hB : ∀ v, bounded_approximation_property D j s (B v)) (sieve_map_definition : Option (Bool × Fin 5) → Option M)
    (row sd : Bool) :
    bounded_approximation_property D j (5 * 2 ^ l + 2 * s) fun a : Bool × Fin 4 ⊕ M → polynomial_function l =>
      lifted_weight_fn B row sd (fun p => a (.inl p)) fun o => (sieve_map_definition o).elim 0 fun m => a (.inr m) := by
  refine ((bounded_approximation_property.marginalize (B := Fin 5) (bounded_approximation_property.prod_finite (J := Bool) fun b => (hB (four_element_index row sd b)).comp
    (t := fun y : (Bool × Fin 4 ⊕ M) ⊕ Fin 5 → polynomial_function l =>
      option_elim_selector ((sieve_map_definition none).elim 0 fun m => y (.inl (.inr m)))
      (fun t => y (.inl (.inl (b, t)))) fun c => if c = row then fun q => y (.inr q)
        else fun q => (sieve_map_definition (some (b == sd, q))).elim 0 fun m => y (.inl (.inr m)))
    fun i => ?_)).mono (by simp)).congr fun a => rfl
  rcases i with _ | (t | ⟨_ | _, q⟩) <;> cases row <;>
    first | exact is_projection.block_to_move _ | exact is_projection.opt _ _

omit [Val] in
lemma support_vanishing {eval_shift_hom : Fin 5 → Prop}
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ eval_shift_hom q → y (some (.inr (!row, q))) = 0)
    {x z} (h : lifted_weight_fn B row false x z ≠ 0) (t : Bool) {q : Fin 5} (hq : ¬ eval_shift_hom q) :
    z (some (t, q)) = 0 := by
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have := h0 _ _ (fun h' => hi (prod_eq_zero (mem_univ (!t)) h')) q hq
  cases row <;> cases t <;> simpa [option_elim_selector] using this

lemma multilinear_decomposition_property.step_indicator_diff_orthogonal_pair_lattice_steps (hB : ∀ v, bounded_approximation_property D j s (B v)) (eval_shift_hom : Fin 5 → Prop)
    (h0 : ∀ v y, B v y ≠ 0 → ∀ q, ¬ eval_shift_hom q → y (some (.inr (!row, q))) = 0)
    (hM : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, eval_shift_hom p.2} = card M) :
    multilinear_decomposition_property D j (5 * 2 ^ l + 2 * s) row M (decomposable_sum_product_formula B) := by
  obtain ⟨sieve_map_definition, hrd⟩ := sum_reindex_via_bijection (V := polynomial_function l) (K := valuation_and_derivative_properties) (M := M)
    (fun o : Option (Bool × Fin 5) => ∀ p ∈ o, eval_shift_hom p.2) (by convert hM)
  refine ⟨_, fun sd => via_bounded_approximation_arrays hB sieve_map_definition row sd,
    fun x => (sum_expansion_bounded_approximation_arrays row x).trans (hrd _ fun z hz o hc => ?_)⟩
  rcases o with _ | ⟨t, q⟩
  · simp at hc
  · have hf : lifted_weight_fn B row false (fun p => x (four_element_index row false p.1) p.2) z ≠ 0 := fun h' =>
      hz (by simp [Fintype.prod_bool, h'])
    exact support_vanishing h0 hf t (by simpa using hc)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.bounded_approximation_arrays
