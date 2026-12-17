module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_submodule_elimination
public import Proofs.lattice_sequence_convolution
import Proofs.relation_modular_law

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

def log_weighted_summability (f : Nat.Primes → ℝ≥0∞) : Prop :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace log_weighted_summability
variable {f g : Nat.Primes → ℝ≥0∞}

theorem zero_2 : log_weighted_summability fun _ => 0 := by
  simp [log_weighted_summability]
theorem mono (hg : log_weighted_summability g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : log_weighted_summability f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : log_weighted_summability f) (hg : log_weighted_summability g) : log_weighted_summability fun ℓ => f ℓ + g ℓ := by
  simp_all [log_weighted_summability, mul_add, ENNReal.tsum_add]
theorem log_weighted_summability_finite (hf : log_weighted_summability f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h =>
  ENNReal.ne_top_of_tsum_ne_top hf ℓ (by
    rw [h, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'])
theorem log_weighted_summability_summable (hf : log_weighted_summability f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal :=
  (ENNReal.summable_toReal hf).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)]
theorem log_weighted_summability_dominated (hf : log_weighted_summability f) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.log_weighted_summability_summable.mul_left c).of_norm_bounded fun ℓ => by
    simpa [abs_mul, mul_assoc] using mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end log_weighted_summability

namespace matroid_structure_entropy_decomposition_determinant_3
variable {A : matroid_structure_entropy_decomposition_determinant_3}

variable (A) in
abbrev product_lattice_type := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_4.Sub Unit

instance : IsModularLattice A.product_lattice_type where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1,
      fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def delta_object (S : A.M.Sub Unit) : A.product_lattice_type := (S, fun ℓ => A.stab_preserved_under ℓ S)

namespace product_lattice_type
def of_submodule (a : A.product_lattice_type) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.stab_preserved_under ℓ a.1) (a.2 ℓ)

structure good_function_structure_probabilistic_independence_bounds (a : A.product_lattice_type) : Prop where
  word : A.sub_module_closure_inductive a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.stab_preserved_under ℓ a.1
  fin : log_weighted_summability a.of_submodule

variable {a b : A.product_lattice_type}

theorem sub_unit_valuation_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (delta_object S).of_submodule ℓ = 0 :=
  (A.pl ℓ).T.rel_zero_of_le le_rfl

theorem conv_sub_unit_is_conv_sub {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : (delta_object S).good_function_structure_probabilistic_independence_bounds :=
  ⟨h, fun _ => le_rfl, log_weighted_summability.zero_2.mono fun ℓ => (sub_unit_valuation_zero S ℓ).le⟩

private theorem valuation_sup_le_sup_valuation (ℓ : Nat.Primes) :
    A.stab_preserved_under ℓ a.1 ⊔ A.stab_preserved_under ℓ b.1 ≤ A.stab_preserved_under ℓ (a.1 ⊔ b.1) :=
  sup_le ((A.stab_preserved_under ℓ).mono le_sup_left) ((A.stab_preserved_under ℓ).mono le_sup_right)

theorem valuation_join_meet_identity (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) (ℓ : Nat.Primes) :
    (a ⊔ b).of_submodule ℓ + (a ⊓ b).of_submodule ℓ =
      a.of_submodule ℓ + b.of_submodule ℓ + (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (a.1 ⊔ b.1)) (A.stab_preserved_under ℓ a.1 ⊔ A.stab_preserved_under ℓ b.1) := by
  show (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (a.1 ⊔ b.1)) (a.2 ℓ ⊔ b.2 ℓ) +
    (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (a.1 ⊓ b.1)) (a.2 ℓ ⊓ b.2 ℓ) = _
  rw [(A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) (valuation_sup_le_sup_valuation ℓ), submodule_map_inf, add_assoc,
    ← (A.pl ℓ).T.rel_modular_identity_submodule_relation_properties (ha.le ℓ) (hb.le ℓ)]
  exact add_comm _ _

variable (d : entropy_structure A)
include d

theorem valuation_correction_nonneg (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) :
    log_weighted_summability fun ℓ => (A.pl ℓ).T.rel (A.stab_preserved_under ℓ (a.1 ⊔ b.1)) (A.stab_preserved_under ℓ a.1 ⊔ A.stab_preserved_under ℓ b.1) := by
  simpa [log_weighted_summability, total_log_prime_weighted_measure, prime_local_relation_measure, matrix_map_int_to_ring, Matrix.fromCols_map, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_fromCols_eq_sup, A.sub_module_cond] using
    d.summable (Matrix.fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) ℤ) _ (good_closed_under_sum_type ha.word hb.word)

theorem good_function_structure_probabilistic_independence_bounds.sup_2 (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊔ b).good_function_structure_probabilistic_independence_bounds :=
  ⟨good_closed_under_join ha.word hb.word, fun ℓ => (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans (valuation_sup_le_sup_valuation ℓ),
    ((ha.fin.add hb.fin).add (valuation_correction_nonneg d ha hb)).mono fun ℓ =>
      le_self_add.trans_eq (valuation_join_meet_identity ha hb ℓ)⟩

theorem good_function_structure_probabilistic_independence_bounds.inf_2 (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊓ b).good_function_structure_probabilistic_independence_bounds :=
  ⟨good_closed_under_meet ha.word hb.word,
    fun ℓ => (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans_eq (submodule_map_inf ℓ _ _).symm,
    ((ha.fin.add hb.fin).add (valuation_correction_nonneg d ha hb)).mono fun ℓ =>
      le_add_self.trans_eq (valuation_join_meet_identity ha hb ℓ)⟩

theorem weighted_valuation_sum_identity (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).of_submodule ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).of_submodule ℓ).toReal =
      ∑' ℓ, w ℓ * (a.of_submodule ℓ).toReal + ∑' ℓ, w ℓ * (b.of_submodule ℓ).toReal +
        ∑' ℓ, w ℓ * A.prime_join_defect ℓ a.1 b.1 := by
  have hs := (ha.sup_2 d hb).fin
  have hi := (ha.inf_2 d hb).fin
  have hd := valuation_correction_nonneg d ha hb
  have hd' : Summable fun ℓ => w ℓ * A.prime_join_defect ℓ a.1 b.1 := hd.log_weighted_summability_dominated hw
  refine ((hs.log_weighted_summability_dominated hw).hasSum.add (hi.log_weighted_summability_dominated hw).hasSum).unique ?_
  convert ((ha.fin.log_weighted_summability_dominated hw).hasSum.add (hb.fin.log_weighted_summability_dominated hw).hasSum).add hd'.hasSum
    using 1
  funext ℓ
  rw [← mul_add, ← ENNReal.toReal_add (hs.log_weighted_summability_finite ℓ) (hi.log_weighted_summability_finite ℓ), valuation_join_meet_identity ha hb ℓ,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ha.fin.log_weighted_summability_finite ℓ, hb.fin.log_weighted_summability_finite ℓ⟩) (hd.log_weighted_summability_finite ℓ),
    ENNReal.toReal_add (ha.fin.log_weighted_summability_finite ℓ) (hb.fin.log_weighted_summability_finite ℓ), prime_join_defect]
  ring
end product_lattice_type

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem sub_unit_map_bot_is_bot : delta_object (⊥ : A.M.Sub Unit) = ⊥ :=
  Prod.ext rfl (funext fun ℓ => bot_eq_bot ℓ)

theorem sub_unit_map_monotone : Monotone (delta_object : A.M.Sub Unit → A.product_lattice_type) := fun _ _ h =>
  ⟨h, fun ℓ => (A.stab_preserved_under ℓ).mono h⟩

theorem conv_exceeds_map_pointwise (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) : ideal_norm_height_bounds.antitone_bounded_sequence r fun j => delta_object (Y j) :=
  ⟨sub_unit_map_monotone.comp_antitone hY.anti, fun j => sub_unit_map_monotone (hY.top j),
    fun j hj => by rw [hY.bot j hj, sub_unit_map_bot_is_bot]⟩

def conv_sub_convolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.product_lattice_type :=
  ideal_norm_height_bounds.conv r (fun j => delta_object (Y j)) (fun j => delta_object (Z j)) i

theorem conv_first_component_eq (i : ℤ) : (conv_sub_convolution r Y Z i).1 = ideal_norm_height_bounds.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp Prod.fst (fun _ _ => rfl) rfl

theorem conv_second_component_formula (i : ℤ) (ℓ : Nat.Primes) :
    (conv_sub_convolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.stab_preserved_under ℓ (Y j ⊓ Z (i - j)) := by
  rw [conv_sub_convolution, ideal_norm_height_bounds.conv,
    Finset.apply_sup_eq_sup_comp (fun a : A.product_lattice_type => a.2 ℓ) (fun _ _ => rfl) rfl]
  simp only [Function.comp_def, submodule_map_inf]
  rfl

theorem conv_result_is_valid (d : entropy_structure A) (h : ∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j)) (i : ℤ) :
    (conv_sub_convolution r Y Z i).good_function_structure_probabilistic_independence_bounds := by
  unfold conv_sub_convolution ideal_norm_height_bounds.conv
  exact Finset.sup_induction (by rw [← sub_unit_map_bot_is_bot]; exact product_lattice_type.conv_sub_unit_is_conv_sub bottom_submodule_is_good)
    (fun _ h₁ _ h₂ => h₁.sup_2 d h₂)
    fun j _ => (product_lattice_type.conv_sub_unit_is_conv_sub (h j).1).inf_2 d (product_lattice_type.conv_sub_unit_is_conv_sub (h (i - j)).2)

theorem convolution_main_inequality (d : entropy_structure A) (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) (one_point_weighted_sum_probabilistic_independence_bounds : ideal_norm_height_bounds.antitone_bounded_sequence r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((conv_sub_convolution r Y Z i).of_submodule ℓ).toReal -
          2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i) := by
  have h_eval_eq_2 : ∀ S, χ (delta_object S).1 - ∑' ℓ, w ℓ * ((delta_object S).of_submodule ℓ).toReal = χ S := fun S => by
    simp [product_lattice_type.sub_unit_valuation_zero]; rfl
  have key := ideal_norm_height_bounds.conv_subadditivity_bound (conv_exceeds_map_pointwise hY) (conv_exceeds_map_pointwise one_point_weighted_sum_probabilistic_independence_bounds) hq (congrArg delta_object h0)
    product_lattice_type.good_function_structure_probabilistic_independence_bounds (fun j => ⟨product_lattice_type.conv_sub_unit_is_conv_sub (h j).1, product_lattice_type.conv_sub_unit_is_conv_sub (h j).2⟩)
    (fun _ _ ha hb => ha.sup_2 d hb) (fun _ _ ha hb => ha.inf_2 d hb)
    (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.of_submodule ℓ).toReal) (by rw [← sub_unit_map_bot_is_bot, h_eval_eq_2, h₀]) e
    fun a b ha hb => by
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith [product_lattice_type.weighted_valuation_sum_identity d ha hb hw, hχ a.1 b.1 ha.word hb.word]
  have hc : ∀ i, ideal_norm_height_bounds.conv r (fun j => delta_object (Y j)) (fun j => delta_object (Z j)) i = conv_sub_convolution r Y Z i :=
    fun _ => rfl
  simp only [h_eval_eq_2, Finset.sum_sub_distrib, hc, conv_first_component_eq] at key
  linarith

end matroid_structure_entropy_decomposition_determinant_3
end entropy_decomposition_determinant
