module

public import Proofs.circuit_complexity_encoding_9
public import Proofs.low_rank_approximation

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list
structure decision_tree_structure (l : ℕ) where
  bool_prod_fin_succ2 : Type
  mass_structure : bool_prod_fin_succ2 → Type
  [choice_I2_lower_bound : Fintype bool_prod_fin_succ2] [choice_alpha_exponential_bound : ∀ k, Fintype (mass_structure k)]
  base : ∀ k, (mass_structure k → galois_setting l) → weight_data
attribute [instance] decision_tree_structure.choice_I2_lower_bound decision_tree_structure.choice_alpha_exponential_bound
def decision_tree_structure.tale_point_data {l} (𝓜 : decision_tree_structure l) (Λ : Type) (f : (Λ → galois_setting l) → weight_data) : Prop :=
  ∃ (k : 𝓜.bool_prod_fin_succ2) (arg : 𝓜.mass_structure k → Option Λ) (sh : 𝓜.mass_structure k → bool_vec l),
    ∀ a, f a = 𝓜.base k fun r p => (arg r).elim 0 a (p + sh r)
def computable_with_card_bound {R N : Type} (m S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    card I ≤ m ∧ (∀ ω, ν ω = dec (μ ω)) ∧ expressible_with_equality_constraint S μ
def truncation_cone_approximation {T W : Type} [Zero W] (x : T → W) : Option (Option T) → W → Prop
  | none, w => w = 0
  | some none, _ => True
  | some (some t), w => w = x t

namespace bounded_approximation_arrays
variable {R R' N α ι : Type} {M S M' S' c c' : ℕ} {ν : (R → F) → N}

def computable_with_exp_bound (M S : ℕ) (ν : (R → F) → N) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (μ : (R → F) → I → F) (dec : (I → F) → N),
    2 ^ card I ≤ M ∧ (∀ ω, ν ω = dec (μ ω)) ∧ expressible_with_equality_constraint S μ
lemma computable_with_exp_bound.mono (h : computable_with_exp_bound M S ν) (h1 : M ≤ M') (h2 : S ≤ S') : computable_with_exp_bound M' S' ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, d, a.trans h1, b, degree_monotone_circuit_complexity_encoding c h2⟩
lemma computable_with_exp_bound.map (h : computable_with_exp_bound M S ν) (g : N → α) : computable_with_exp_bound M S fun ω => g (ν ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, μ, g ∘ d, a, fun ω => congrArg g (b ω), c⟩
lemma computable_with_exp_bound.comp (h : computable_with_exp_bound M S ν) (r : R → R') : computable_with_exp_bound M S fun ω => ν fun i => ω (r i) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h; exact ⟨I, _, _, d, a, fun ω => b _, measurable_precompose c (Sum.map r id)⟩
lemma computable_with_exp_bound.const (n : N) : computable_with_exp_bound 1 0 fun _ : R → F => n :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => n, by simp, fun _ => rfl,
    measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun _ => by simp [funext_iff]⟩
lemma computable_with_exp_bound.Sub_prod [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, computable_with_exp_bound M S (ν i)) :
    computable_with_exp_bound (M ^ card ι) (card ι * S) fun ω i => ν i ω := by
  choose I _ μ dec h1 h2 h3 using h
  refine ⟨Σ i, I i, inferInstance, fun ω k => μ k.1 ω k.2, fun u i => dec i fun k => u ⟨i, k⟩, ?_,
    fun ω => funext fun i => h2 i ω, measurable_congr_circuit_complexity_encoding (measurable_forall fun i => measurable_precompose (h3 i) (Sum.map id (Sigma.mk i)))
      fun x => by simp [funext_iff, Sigma.forall]⟩
  rw [Fintype.card_sigma, ← prod_pow_eq_pow_sum]
  exact prod_le_pow_card _ _ _ fun i _ => h1 i
lemma computable_with_exp_bound.computable_pair_computable_function_closure_5_2 {ν' : (R → F) → α} (h : computable_with_exp_bound M S ν) (h' : computable_with_exp_bound M' S' ν') :
    computable_with_exp_bound (M * M') (S + S') fun ω => (ν ω, ν' ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  obtain ⟨I', _, μ', d', a', b', c'⟩ := h'
  exact ⟨I ⊕ I', inferInstance, fun ω => Sum.elim (μ ω) (μ' ω), fun u => (d fun k => u (.inl k),
    d' fun k => u (.inr k)), by rw [Fintype.card_sum, pow_add]; gcongr, fun ω => by simp [b, b'],
    measurable_congr_circuit_complexity_encoding (measurable_and (measurable_precompose c (Sum.map id .inl)) (measurable_precompose c' (Sum.map id .inr)))
      fun x => by simp [funext_iff]⟩
lemma computable_with_exp_bound.G_sum [Fintype ι] (h : computable_with_exp_bound M S ν) (r : ι → Option R) (f : ι → N → F → ℕ) (w : ℕ)
    (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) < 2 ^ (w + 1)) :
    computable_with_exp_bound (2 ^ (w + 1)) (S + 400 * (card ι + 1) * M * 2 ^ (w + 1)) fun ω =>
                              ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  have hf : ∀ j n t, f j n t < 2 ^ (w + 1) := fun j n t =>
    (single_le_sum (f := fun j => f j n t) (fun _ _ => zero_le) (mem_univ j)).trans_lt (hw n fun _ => t)
  refine ⟨Fin (w + 1), inferInstance, fun ω => inv_fun_decode _ (∑ j, f j (ν ω) ((r j).elim 0 ω)), fin_function_fin_equiv_combinatorics, by simp,
    fun ω => (encode_decode_roundtrip_combinatorics (hw _ _)).symm, ?_⟩
  have k := expressible_with_equality_constraint.use (g := fun (x : R ⊕ Fin (w + 1) → F) => μ fun i => x (.inl i)) (measurable_precompose c (Sum.map Sum.inl id))
    (encode_group_function_constraint (G := ι) (v := fun x j => f j (d fun i => x (.inr i)) ((r j).elim 0 fun i => x (.inl (.inl i))))
      (p := fun x v => fin_function_fin_equiv_combinatorics (fun i => x (.inl (.inr i))) = ∑ j, v j) (fun _ _ => hf _ _ _)
      (measurable_forall fun j => low_degree_composition_bound (K := Option (I ⊕ Fin (w + 1))) (g := fun (x : ((R ⊕ Fin (w + 1)) ⊕ I) ⊕ ι × Fin (w + 1) → F) k => k.elim ((r j).elim 0 fun i =>
        x (.inl (.inl (.inl i)))) fun k => x (k.map Sum.inr (j, ·))) (by
          rintro (_ | k)
          · cases r j; exacts [depends_on_single_coord.const _, depends_on_single_coord.G_base_variable _]
          · exact depends_on_single_coord.G_base_variable _)
        fun u => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (fun i => u (some (.inr i))) = f j (d fun i => u (some (.inl i))) (u none)))
      (encode_sum_constraint (fun _ _ => depends_on_single_coord.G_base_variable _) fun _ => depends_on_single_coord.G_base_variable _))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding k ?_) fun x => prop_to_field_indicator_iff ?_
  · have h1 : card I < 2 ^ card I := Nat.lt_two_pow_self
    have h2 : w + 1 < 2 ^ (w + 1) := Nat.lt_two_pow_self
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ _ (_ + (w + 1)), pow_add 2 (card I)]
    generalize 2 ^ (w + 1) = t at *
    have h3 : t ≤ M * t := Nat.le_mul_of_pos_left _ (by omega)
    have h4 : M ≤ M * t := Nat.le_mul_of_pos_right _ (by omega)
    have h5 := Nat.mul_le_mul_right t a
    rw [mul_assoc (400 * _)]
    generalize M * t = q at *
    nlinarith [Nat.mul_le_mul_left (card ι) h5, Nat.mul_le_mul_left (card ι) (h2.trans_le h3)]
  · simp only [Sum.elim_inl, Sum.elim_inr, ← b]
    exact ⟨fun h => h ▸ encode_decode_roundtrip_combinatorics (hw _ _), encode_injective_circuit_complexity_encoding_2⟩

variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : growth_data_sorting_network_permutation_bounds (Fin z) z}
lemma gamma_monotone_bounded_approximation_arrays (h : c ≤ c') : Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c' := c_bound h
lemma gamma_mul_le (n) : n * Γ.weight_function_sieve_bilinear_intersection_axioms c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (n + c) := S_bound_mul_le_shift n
lemma gamma_add_le {a b} (h : a ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c) (h' : b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c') : a + b ≤ Γ.weight_function_sieve_bilinear_intersection_axioms (2 + (c + c')) := S_bound_add_le_shift h h'
lemma gamma_weight_function_power_bound : z ^ c ≤ Γ.weight_function_sieve_bilinear_intersection_axioms c := z_pow_le_gamma_bound
def with_gamma_bound (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := computable_with_exp_bound (z ^ (c + 2)) (Γ.weight_function_sieve_bilinear_intersection_axioms c) ν
def with_gamma_self_bound (Γ : growth_data_sorting_network_permutation_bounds (Fin z) z) (c : ℕ) (ν : (R → F) → N) : Prop := computable_with_exp_bound (Γ.weight_function_sieve_bilinear_intersection_axioms c) (Γ.weight_function_sieve_bilinear_intersection_axioms c) ν
lemma with_gamma_bound.mono (h : with_gamma_bound Γ c ν) (hc : c ≤ c') : with_gamma_bound Γ c' ν := computable_with_exp_bound.mono h (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega)) (gamma_monotone_bounded_approximation_arrays hc)
lemma with_gamma_self_bound.mono (h : with_gamma_self_bound Γ c ν) (hc : c ≤ c') : with_gamma_self_bound Γ c' ν := computable_with_exp_bound.mono h (gamma_monotone_bounded_approximation_arrays hc) (gamma_monotone_bounded_approximation_arrays hc)
lemma with_gamma_bound.gamma_bound_to_self_bound (h : with_gamma_bound Γ c ν) : with_gamma_self_bound Γ (c + 2) ν := computable_with_exp_bound.mono h gamma_weight_function_power_bound (gamma_monotone_bounded_approximation_arrays (by omega))
lemma with_gamma_self_bound.up (h : with_gamma_self_bound Γ c ν) : with_gamma_self_bound (Γ.up c) 0 ν :=
  computable_with_exp_bound.mono h (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]) (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms])
lemma with_gamma_bound.map (h : with_gamma_bound Γ c ν) (g : N → α) : with_gamma_bound Γ c fun ω => g (ν ω) := computable_with_exp_bound.map h g
lemma with_gamma_bound.congr (h : with_gamma_bound Γ c ν) {ν'} (e : ∀ ω, ν' ω = ν ω) : with_gamma_bound Γ c ν' := by rwa [funext e]
lemma with_gamma_bound.comp (h : with_gamma_bound Γ c ν) (r : R → R') : with_gamma_bound Γ c fun ω => ν fun i => ω (r i) := computable_with_exp_bound.comp h r
lemma with_gamma_bound.const (n : N) : with_gamma_bound Γ c fun _ : R → F => n := (computable_with_exp_bound.const n).mono (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) zero_le) zero_le
lemma with_gamma_bound.Sub_prod [Fintype ι] {ν : ι → (R → F) → N} (h : ∀ i, with_gamma_bound Γ c (ν i)) :
    with_gamma_bound Γ (card ι * (c + 2) + c) fun ω i => ν i ω :=
  (computable_with_exp_bound.Sub_prod h).mono (by rw [← pow_mul]; exact pow_le_pow_of_le_sorting_network_permutation_bounds (by nlinarith)) ((gamma_mul_le _).trans (gamma_monotone_bounded_approximation_arrays (by nlinarith)))
lemma with_gamma_bound.computable_pair_computable_function_closure_5_2 {ν' : (R → F) → α} (h : with_gamma_bound Γ c ν) (h' : with_gamma_bound Γ c' ν') :
    with_gamma_bound Γ (2 + (c + c')) fun ω => (ν ω, ν' ω) :=
  (computable_with_exp_bound.computable_pair_computable_function_closure_5_2 h h').mono ((mul_le_pow_2 le_rfl le_rfl).trans (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))) (gamma_add_le le_rfl le_rfl)
lemma with_gamma_bound.sum' [Fintype ι] (h : with_gamma_bound Γ c ν) (r : ι → Option R) (f : ι → N → F → ℕ) (hι : cost_structure z c' ι) {m : ℕ}
    (hm : m ≤ z ^ c') (hw : ∀ n (b : ι → F), ∑ j, f j n (b j) ≤ m) (h0 : 0 < m) :
    computable_with_exp_bound (2 * m) (Γ.weight_function_sieve_bilinear_intersection_axioms (2 * c + 2 * c' + 410)) fun ω => ∑ j, f j (ν ω) ((r j).elim 0 ω) := by
  have k : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by have := Nat.pow_log_le_self 2 h0.ne'; omega
  refine (computable_with_exp_bound.G_sum h r f (Nat.log 2 m) fun n b => (hw n b).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two _)).mono k ((gamma_add_le le_rfl ((mul_le_pow_2 (mul_le_pow_2 (mul_le_pow_2 (le_self_pow_sorting_network_permutation_bounds 400)
    (add_le_pow_succ hι (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) le_rfl))) le_rfl) (k.trans (mul_le_pow_2 (le_self_pow_sorting_network_permutation_bounds 2) hm))).trans gamma_weight_function_power_bound)).trans (gamma_monotone_bounded_approximation_arrays (by omega)))
lemma with_gamma_bound.homogeneous_independent_count_bound [Fintype ι] (h : with_gamma_bound Γ c ν) (r : ι → R) (p : ι → N → F → Prop) (hι : cost_structure z c' ι) :
    with_gamma_bound Γ (2 * c + 2 * c' + 410) fun ω => #{j | p j (ν ω) (ω (r j))} := by
  simp only [card_filter]
  exact (h.sum' (fun j => some (r j)) (fun j n t => if p j n t then 1 else 0) hι le_rfl (fun n b => by
    rw [← card_filter]; exact (card_le_univ _).trans hι) (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) zero_le)).mono
    ((mul_le_pow_2 (le_self_pow_sorting_network_permutation_bounds 2) le_rfl).trans (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))) le_rfl
lemma with_gamma_bound.mv_to_adjoin (r : R) : with_gamma_bound Γ 412 fun ω => ω r :=
  (((with_gamma_bound.const (c := 0) ()).homogeneous_independent_count_bound (fun _ : Unit => r) (fun _ _ t => t = 1) (cost_structure.const_nat_is_pred _)).map
    fun n => (n : F)).congr fun ω => by
      have : ∀ a : F, a = ((if a = 1 then 1 else 0 : ℕ) : F) := by decide
      rw [card_filter, Fintype.sum_unique]; convert this _
lemma with_gamma_bound.up {n : (R → F) → ℕ} (h : with_gamma_bound Γ c n) (hn : ∀ ω, n ω ≤ z) (hc : 2 * c + 412 ≤ c') :
    with_gamma_bound (Γ.up c') 0 n := by
  have := hz.out
  refine with_gamma_bound.congr ((h.sum' (fun _ : Unit => none) (fun _ n _ => min n z) (cost_structure.const_nat_is_pred _) (m := z) (by simp)
    (by simp) (by omega)).mono (by simp; nlinarith) ((gamma_monotone_bounded_approximation_arrays hc).trans (by simp [growth_data_sorting_network_permutation_bounds.up, growth_data_sorting_network_permutation_bounds.weight_function_sieve_bilinear_intersection_axioms]))) (by simp [hn])
lemma with_gamma_self_bound.computable_if_computable_function_closure_5 {p : (R → F) → Prop} (h : with_gamma_self_bound Γ c ν) (hp : with_gamma_bound Γ c' p) (g : N → α) (d : α) :
    with_gamma_self_bound Γ (c + 2 * c' + 414) fun ω => if p ω then g (ν ω) else d := by
  have := (((hp.sum' (fun _ : Unit => none) (fun _ n _ => if n then 1 else 0) (cost_structure.const_nat_is_pred _) (m := 1)
    (pow_le_pow_of_le_sorting_network_permutation_bounds (c := 0) zero_le) (fun n _ => by by_cases n <;> simp [*]) one_pos).computable_pair_computable_function_closure_5_2 h).map
    fun s => if s.1 = 1 then g s.2 else d).mono ((gamma_mul_le 2).trans (gamma_monotone_bounded_approximation_arrays (by omega : _ ≤ c + 2 * c' + 414)))
    ((gamma_add_le le_rfl le_rfl).trans (gamma_monotone_bounded_approximation_arrays (by simp; omega : _ ≤ c + 2 * c' + 414)))
  simpa [with_gamma_self_bound] using this

end bounded_approximation_arrays
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
