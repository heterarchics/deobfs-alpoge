module

public import Proofs.function_encoding_boundedness
public import Proofs.low_rank_approximation

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent
structure decision_tree_structure (l : ℕ) where
  decomposition_data_weight_decomposition_proximity : Type
  is_compatible_galois_descent_and_valuation_bounds : decomposition_data_weight_decomposition_proximity → Type
  [i_two_ge_one : Fintype decomposition_data_weight_decomposition_proximity] [inv_gamma_mul_eq_one : ∀ k, Fintype (is_compatible_galois_descent_and_valuation_bounds k)]
  base : ∀ k, (is_compatible_galois_descent_and_valuation_bounds k → boolean_formula l) → p_adic_condition
attribute [instance] decision_tree_structure.i_two_ge_one decision_tree_structure.inv_gamma_mul_eq_one
def decision_tree_structure.shift_le_x {l} (𝓜 : decision_tree_structure l) (Λ : Type) (f : (Λ → boolean_formula l) → p_adic_condition) : Prop :=
  ∃ (k : 𝓜.decomposition_data_weight_decomposition_proximity) (arg : 𝓜.is_compatible_galois_descent_and_valuation_bounds k → Option Λ) (sh : 𝓜.is_compatible_galois_descent_and_valuation_bounds k → bool_vec l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def computable_with_card_bound {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ bracket_structure S μ
def truncation_cone_approximation {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace bounded_approximation_arrays
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def main_hypotheses_bundle_automorphic_transfer_framework_2 (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ bracket_structure S μ
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.mono (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : main_hypotheses_bundle_automorphic_transfer_framework_2 M' S' ν :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, dec, a.trans h1, b, degree_monotone_circuit_complexity_encoding c h2⟩
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.map (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (g : N → α) : main_hypotheses_bundle_automorphic_transfer_framework_2 M S fun ω => g (ν ω) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h; ⟨I, i, μ, g ∘ dec, a, fun ω => congrArg g (b ω), c⟩
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.comp (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (r : R → R') : main_hypotheses_bundle_automorphic_transfer_framework_2 M S fun ω => ν fun i => ω (r i) :=
  let ⟨I, i, μ, dec, a, b, c⟩ := h
  ⟨I, i, fun ω => μ fun j => ω (r j), dec, a, fun _ => b _, reindex_preserves_measure c (Sum.map r id)⟩
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.const (n : N) : main_hypotheses_bundle_automorphic_transfer_framework_2 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => nofun, fun _ => n, by simp, fun _ => rfl,
    measurable_congr_circuit_complexity_encoding constant_one_complexity fun _ => positive_eq_one (funext nofun)⟩
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.iInf_mem_x [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, main_hypotheses_bundle_automorphic_transfer_framework_2 M S (ν i)) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  unfold main_hypotheses_bundle_automorphic_transfer_framework_2 at h; choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun b i => dec i fun a => b ⟨i, a⟩,
    ?_, fun ω => funext fun i => h2 i ω, ?_⟩
  · rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
    exact (prod_le_pow_card _ _ _ fun i _ => h1 i).trans_eq (by simp)
  · refine measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun i => reindex_preserves_measure (h3 i) (Sum.map id (Sigma.mk i))) fun x => prop_to_field_indicator_iff ?_
    simp [funext_iff, Sigma.forall]
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.pair_height_add {ν' : (R → F) → α} (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (h' : main_hypotheses_bundle_automorphic_transfer_framework_2 M' S' ν') :
    main_hypotheses_bundle_automorphic_transfer_framework_2 (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  obtain ⟨I', _, μ', eigenvalue_2_decomposition_partial, h_coeff_eq_15, h2', h_g3_fixed⟩ := h'
  refine ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω),
    fun b => (dec (b ∘ Sum.inl), eigenvalue_2_decomposition_partial (b ∘ Sum.inr)), ?_, fun ω => Prod.ext (h2 ω) (h2' ω), ?_⟩
  · rw [Fintype.card_sum, pow_add]; exact Nat.mul_le_mul h1 h_coeff_eq_15
  · exact measurable_congr_circuit_complexity_encoding (conjunction_measure_additive (reindex_preserves_measure h3 (Sum.map id Sum.inl)) (reindex_preserves_measure h_g3_fixed (Sum.map id Sum.inr)))
      fun x =>
      prop_to_field_indicator_iff (by simp [funext_iff, Sum.forall])
lemma main_hypotheses_bundle_automorphic_transfer_framework_2.height_sum_le_bounded_arithmetic_instances_3 [Fintype ι] (h : main_hypotheses_bundle_automorphic_transfer_framework_2 M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
                                                            ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, dec, hI, hν, hμ⟩ := h
  refine ⟨Fin (w + 1), inferInstance, _, approx_norm, by simp, fun ω => (binary_inverse_left (hw _ _)).symm, ?_⟩
  have hg : bracket_structure S fun x : R ⊕ Fin (w + 1) → F => μ fun i => x (Sum.inl i) :=
    reindex_preserves_measure hμ (Sum.map Sum.inl id)
  have boolean_component_weight (x : (R ⊕ Fin (w + 1)) ⊕ I → F) j :
      f j (dec fun i => x (Sum.inr i)) ((r j).elim 0 fun i => x (Sum.inl (Sum.inl i))) <
        2 ^ (w + 1) :=
    (single_le_sum (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw _ fun _ => _)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (bracket_structure.use hg <| group_encoding_reduction (G := ι) boolean_component_weight
    (p := fun x V => approx_norm (fun k => x (Sum.inl (Sum.inr k))) = ∑ j, V j)
    (universal_quantifier_measure_bound fun j => composition_of_bounded_functions (K := Option (I ⊕ Fin (w + 1)))
      (g := fun y k => k.elim ((r j).elim 0 fun i => y (Sum.inl (Sum.inl (Sum.inl i))))
        (Sum.elim (fun i => y (Sum.inl (Sum.inr i))) fun k => y (Sum.inr (j, k))))
      (by rintro (_ | _ | _) <;> (try cases r j) <;> first | exact depends_on_single_coord.projection_2 _ | exact depends_on_single_coord.const 0)
      fun z => lift_equiv (approx_norm (fun k => z (some (Sum.inr k))) =
        f j (dec fun i => z (some (Sum.inl i))) (z none)))
    (sum_encoding_bound_circuit_complexity_encoding (fun _ _ => depends_on_single_coord.projection_2 _) fun _ => depends_on_single_coord.projection_2 _)) ?_) fun x => ?_
  · have h1 := Nat.lt_two_pow_self (n := card I)
    have h2 := Nat.lt_two_pow_self (n := w + 1)
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_add]
    generalize 2 ^ card I = a at *; generalize 2 ^ (w + 1) = t at *; generalize card ι = n
    have := Nat.le_mul_of_pos_left t (show 0 < M by omega)
    nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul_right t hI), Nat.mul_le_mul_left n this,
      Nat.mul_le_mul_left n h2, Nat.le_mul_of_pos_right M (show 0 < t by omega)]
  · simp only [hν]
    exact prop_to_field_indicator_iff ⟨fun e => (congrArg approx_norm e).trans (binary_inverse_left (hw _ _)), encode_injective_circuit_complexity_encoding_4⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma gamma_monotone_bounded_approximation_arrays (h : c ≤ c') : Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c' := and_le_E6 h
lemma gamma_mul_le (n) : n * Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (n + c) := weighted_coeff_mul_bound n
lemma gamma_add_le {a b} (h : a ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c) (h' : b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c') : a + b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (2 + (c + c')) := sum_gamma_bound h h'
lemma gamma_weight_function_power_bound : z ^ c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c := z_le_gamma
def with_gamma_bound (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := main_hypotheses_bundle_automorphic_transfer_framework_2 (z ^ (c + 2)) (Γ.weight_function_sieve_bilinear_intersection_axioms c) ν
def is_O_at_point (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := main_hypotheses_bundle_automorphic_transfer_framework_2 (Γ.weight_function_sieve_bilinear_intersection_axioms c) (Γ.weight_function_sieve_bilinear_intersection_axioms c) ν
lemma with_gamma_bound.mono (h : with_gamma_bound Γ c ν) (hc : c ≤ c') : with_gamma_bound Γ c' ν := main_hypotheses_bundle_automorphic_transfer_framework_2.mono h (real_pow_mono_int (by omega)) (gamma_monotone_bounded_approximation_arrays hc)
lemma is_O_at_point.mono (h : is_O_at_point Γ c ν) (hc : c ≤ c') : is_O_at_point Γ c' ν := main_hypotheses_bundle_automorphic_transfer_framework_2.mono h (gamma_monotone_bounded_approximation_arrays hc) (gamma_monotone_bounded_approximation_arrays hc)
lemma with_gamma_bound.gamma_bound_to_self_bound (h : with_gamma_bound Γ c ν) : is_O_at_point Γ (c + 2) ν := main_hypotheses_bundle_automorphic_transfer_framework_2.mono h gamma_weight_function_power_bound (gamma_monotone_bounded_approximation_arrays (by omega))
lemma is_O_at_point.up (h : is_O_at_point Γ c ν) : is_O_at_point (Γ.up c) 0 ν :=
  main_hypotheses_bundle_automorphic_transfer_framework_2.mono h (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms])
lemma with_gamma_bound.map (h : with_gamma_bound Γ c ν) (g : N → α) : with_gamma_bound Γ c fun ω => g (ν ω) := main_hypotheses_bundle_automorphic_transfer_framework_2.map h g
lemma with_gamma_bound.congr (h : with_gamma_bound Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : with_gamma_bound Γ c ν' := by
  rwa [show ν' = ν from funext e]
lemma with_gamma_bound.comp (h : with_gamma_bound Γ c ν) (r : R → R') : with_gamma_bound Γ c fun ω => ν fun i => ω (r i) := main_hypotheses_bundle_automorphic_transfer_framework_2.comp h r
lemma with_gamma_bound.const (n : N) : with_gamma_bound Γ c fun _ : R → F => n :=
  (main_hypotheses_bundle_automorphic_transfer_framework_2.const n).mono (Nat.one_le_pow _ _ (by have := hz.out; omega)) (Nat.zero_le _)
lemma with_gamma_bound.iInf_mem_x [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, with_gamma_bound Γ c (ν i)) :
    with_gamma_bound Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (main_hypotheses_bundle_automorphic_transfer_framework_2.iInf_mem_x h).mono (by rw [← pow_mul]; exact real_pow_mono_int (by nlinarith)) ((gamma_mul_le _).trans (gamma_monotone_bounded_approximation_arrays (by nlinarith)))
lemma with_gamma_bound.pair_height_add {ν' : (R → F) → α} (h : with_gamma_bound Γ c ν) (h' : with_gamma_bound Γ c' ν') :
    with_gamma_bound Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (main_hypotheses_bundle_automorphic_transfer_framework_2.pair_height_add h h').mono (by rw [← pow_add]; exact real_pow_mono_int (by omega)) (gamma_add_le le_rfl le_rfl)
lemma with_gamma_bound.sum' [Fintype ι] (h : with_gamma_bound Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ)
    (hι : theta_function_properties_trace_identities_and_valuation_bounds z c' ι) {m : ℕ} (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m)
    (h0 : 0 < m) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 (2 * m) (Γ.weight_function_sieve_bilinear_intersection_axioms (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have h2 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
    have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  exact (main_hypotheses_bundle_automorphic_transfer_framework_2.height_sum_le_bounded_arithmetic_instances_3 h r f (Nat.log 2 m) fun n b =>
    (hw n b).trans_lt (Nat.lt_pow_succ_log_self one_lt_two m)).mono h2 <|
    (gamma_add_le le_rfl ((mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow 400) (add_bound_bounded_arithmetic_instances_2 hι (pow_zero z).ge)) le_rfl)
    (h2.trans (mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow 2) hm))).trans gamma_weight_function_power_bound)).trans (gamma_monotone_bounded_approximation_arrays (by omega))
lemma with_gamma_bound.finsupp_of_tuple [Fintype ι] (h : with_gamma_bound Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : theta_function_properties_trace_identities_and_valuation_bounds z c' ι) :
    with_gamma_bound Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} :=
  with_gamma_bound.congr ((h.sum' (fun j => some (r j)) (fun j n b => if p j n b then 1 else 0) hι le_rfl
    (fun n b => by simpa using (card_filter_le _ _).trans hι) (by have := hz.out; positivity)).mono
    ((mul_bound_bounded_arithmetic_instances_2 (nat_le_self_pow 2) le_rfl).trans (real_pow_mono_int (by omega))) le_rfl) fun _ => card_filter _ _
lemma with_gamma_bound.mv_coeff_divisibility (r : R) : with_gamma_bound Γ 412 fun ω => ω r := by
  refine with_gamma_bound.congr ((((with_gamma_bound.const (c := 0) ()).finsupp_of_tuple (c' := 0) (fun _ : Unit => r)
    (fun _ _ t => t = 1) (by simp [theta_function_properties_trace_identities_and_valuation_bounds])).map fun k : ℕ => (k : F)).mono (by omega)) fun ω => ?_
  rcases (by decide : ∀ t : F, t = 0 ∨ t = 1) (ω r) with e | e <;> simp [e]
lemma with_gamma_bound.up {n : (R → F) → ℕ} (h : with_gamma_bound Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    with_gamma_bound (Γ.up c') 0 n := by
  have := hz.out
  refine with_gamma_bound.congr ((h.sum' (c' := 1) (m := z) (fun _ : Unit => none) (fun _ k _ => min k z)
    (by simp [theta_function_properties_trace_identities_and_valuation_bounds]; omega) (by simp) (by simp) (by omega)).mono (by rw [zero_add, sq]; nlinarith)
    ((gamma_monotone_bounded_approximation_arrays (by omega)).trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]))) fun ω => by simp [min_eq_left (hn ω)]
lemma is_O_at_point.ite_bound {p : (R → F) → Prop} (h : is_O_at_point Γ c ν) (hp : with_gamma_bound Γ c' p) (g : N → α) (d : α) :
    is_O_at_point Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have hs := hp.sum' (c' := 0) (fun _ : Unit => none) (fun _ q _ => if q then 1 else 0)
    (by simp [theta_function_properties_trace_identities_and_valuation_bounds])
    (by simp) (fun q _ => by by_cases hq : q <;> simp [hq]) one_pos
  rw [show (fun ω => if p ω then g (ν ω) else d) = fun ω =>
    if (∑ _ : Unit, if p ω then 1 else 0) = 1 then g (ν ω) else d from
    funext fun ω => by simp]
  exact ((hs.pair_height_add h).map fun q => if q.1 = 1 then g q.2 else d).mono
    ((gamma_mul_le 2).trans (gamma_monotone_bounded_approximation_arrays (by omega)))
    ((gamma_add_le le_rfl le_rfl).trans (gamma_monotone_bounded_approximation_arrays (by omega)))

end bounded_approximation_arrays
end
end entropy_decomposition_determinant.circuit_complexity_encoding
