import Proofs.valuation_independence

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem size_L_at_least_one (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem L_le_size_L (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem size_le_iff {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem sz_pos (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (size_L_at_least_one u s))

variable [Field M]

theorem exp_log_size_eq_size_valuation (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (norm_of_finset a s v) = size (fun i => v (a i)) s := Real.exp_log (sz_pos _ _)

theorem log_size_nonneg (a : ι → M) (s : Finset ι) : 0 ≤ norm_of_finset a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast size_L_at_least_one _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem valuation_trivial_on_base_valuation_implication_chain_2.entry_le_one {v : Valuation M ℝ≥0} (h : valuation_trivial_on_base_valuation_implication_chain_2 F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem bounded_set_by_valuation_function.mono (h : φ ≤ ψ) : bounded_set_by_valuation_function F φ ⊆ bounded_set_by_valuation_function F ψ := fun _ hf v frame_derivative_formula => (hf v frame_derivative_formula).trans (Real.exp_le_exp.2 (h v))

theorem bounded_set_by_valuation_function.mul (hf : f ∈ bounded_set_by_valuation_function F φ) (hg : g ∈ bounded_set_by_valuation_function F ψ) : f * g ∈ bounded_set_by_valuation_function F (φ + ψ) := fun v frame_derivative_formula => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v frame_derivative_formula) (hg v frame_derivative_formula) (by positivity) (by positivity)

theorem bounded_set_by_valuation_function.const (c : F) : algebraMap F M c ∈ bounded_set_by_valuation_function F (0 : Valuation M ℝ≥0 → ℝ) := fun v frame_derivative_formula => by
  simpa using frame_derivative_formula.entry_le_one c

theorem bounded_set_by_valuation_function.multiset_nil : (1 : M) ∈ bounded_set_by_valuation_function F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using bounded_set_by_valuation_function.const (M := M) (1 : F)

theorem bounded_set_by_valuation_function.pow (hf : f ∈ bounded_set_by_valuation_function F φ) (n : ℕ) : f ^ n ∈ bounded_set_by_valuation_function F (n • φ) := by
  induction n with
  | zero => simpa using bounded_set_by_valuation_function.multiset_nil
  | succ n ih => rw [pow_succ, succ_nsmul]; exact bounded_set_by_valuation_function.mul ih hf

theorem bounded_set_by_valuation_function.finprod_2 {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ bounded_set_by_valuation_function F (φ i)) :
    ∏ i ∈ s, f i ∈ bounded_set_by_valuation_function F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bounded_set_by_valuation_function.multiset_nil
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact bounded_set_by_valuation_function.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem bounded_set_by_valuation_function.norm_of_finset {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ bounded_set_by_valuation_function F (norm_of_finset a s) := fun v _ => by
  rw [exp_log_size_eq_size_valuation]; exact_mod_cast L_le_size_L (fun i => v (a i)) h

variable (F φ) in
def submodule_4 : Submodule F M where
  carrier := bounded_set_by_valuation_function F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v frame_derivative_formula := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v frame_derivative_formula) (hb v frame_derivative_formula)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using bounded_set_by_valuation_function.mul (bounded_set_by_valuation_function.const c) ha

theorem bounded_set_by_valuation_function.span_closed {S : Set M} (h : S ⊆ bounded_set_by_valuation_function F φ) (hf : f ∈ Submodule.span F S) : f ∈ bounded_set_by_valuation_function F φ :=
  Submodule.span_le (p := submodule_4 F φ) |>.2 h hf

theorem bounded_set_by_valuation_function.mul_inverse_iff {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ bounded_set_by_valuation_function F (φ - valuation_implication_chain.norm_of_finset a s) ↔ f ∈ bounded_set_by_valuation_function F φ ∧ ∀ i ∈ s, f * a i ∈ bounded_set_by_valuation_function F φ := by
  refine ⟨fun h => ⟨bounded_set_by_valuation_function.mono (sub_le_self _ (log_size_nonneg a s)) h, fun i hi => ?_⟩, fun h v frame_derivative_formula => ?_⟩
  · simpa using bounded_set_by_valuation_function.mul h (bounded_set_by_valuation_function.norm_of_finset a hi)
  · rw [Pi.sub_apply, Real.exp_sub, exp_log_size_eq_size_valuation, le_div_iff₀ (sz_pos _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v frame_derivative_formula, fun i hi => by rw [← map_mul]; exact h.2 i hi v frame_derivative_formula⟩
    exact_mod_cast this

theorem algebraic_independence_bounding.mem_2 (h : 0 ≤ φ) : φ ∈ algebraic_independence_bounding F := ⟨1, one_ne_zero, bounded_set_by_valuation_function.mono h bounded_set_by_valuation_function.multiset_nil⟩

theorem algebraic_independence_bounding.add (h : φ ∈ algebraic_independence_bounding F) (h' : ψ ∈ algebraic_independence_bounding F) : φ + ψ ∈ algebraic_independence_bounding F :=
  let ⟨f, pair_zero_eq_encode_decode_state, hf⟩ := h
  let ⟨g, g_at_base, hg⟩ := h'
  ⟨f * g, mul_ne_zero pair_zero_eq_encode_decode_state g_at_base, bounded_set_by_valuation_function.mul hf hg⟩

theorem algebraic_independence_bounding.nat_smul (h : φ ∈ algebraic_independence_bounding F) (n : ℕ) : n • φ ∈ algebraic_independence_bounding F :=
  let ⟨f, pair_zero_eq_encode_decode_state, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n pair_zero_eq_encode_decode_state, bounded_set_by_valuation_function.pow hf n⟩

theorem adjoin_is_algebraic_valuation_implication_chain_2.mono {A B : Finset M} (h : adjoin_is_algebraic_valuation_implication_chain_2 F A) (hAB : A ⊆ B) : adjoin_is_algebraic_valuation_implication_chain_2 F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem compatibility_condition_extension_data_boundedness.zero_2 : compatibility_condition_extension_data_boundedness F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem compatibility_condition_extension_data_boundedness.mono (h : compatibility_condition_extension_data_boundedness F S d) (hS : S ⊆ T) : compatibility_condition_extension_data_boundedness F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem compatibility_condition_extension_data_boundedness.of_linear_independent {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : compatibility_condition_extension_data_boundedness F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem bounded_independent_size.mono (h : bounded_independent_size F T d) (hS : S ⊆ T) (hd : d ≤ e) : bounded_independent_size F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem bounded_independent_size.common_zero_gives_projective_point (h : bounded_independent_size F S d) : ∃ e, compatibility_condition_extension_data_boundedness F S e ∧ bounded_independent_size F S e := by
  classical
  exact ⟨Nat.findGreatest (compatibility_condition_extension_data_boundedness F S) d, Nat.findGreatest_spec d.zero_le compatibility_condition_extension_data_boundedness.zero_2,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem bounded_independent_size.comb_factorization_exists (h : bounded_independent_size F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.common_zero_gives_projective_point
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C valuation_subring_integrality_condition_def : Set G} {A : G}

theorem convex_cone_data.convex_set_nat_smul_mem (h : convex_cone_data C valuation_subring_integrality_condition_def) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.computable_add_bounded_height_framework _ ih _ hA

theorem convex_cone_data.convex_set_nat_smul_mem_all (h : convex_cone_data C valuation_subring_integrality_condition_def) (hA : A ∈ valuation_subring_integrality_condition_def) (n : ℕ) : n • A ∈ valuation_subring_integrality_condition_def := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.add_closed _ ih _ hA

end

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
