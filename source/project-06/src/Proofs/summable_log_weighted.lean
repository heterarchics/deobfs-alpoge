module

public import Proofs.entropy_step_convolution
public import Proofs.matrix_map_lattice_preservation
public import Proofs.lattice_convolution
import Proofs.modular_law_relations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

def summable_log_weighted (f : Nat.Primes → ℝ≥0∞) : Prop := ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * f ℓ ≠ ∞

namespace summable_log_weighted
variable {f g : Nat.Primes → ℝ≥0∞}

theorem zero_2 : summable_log_weighted fun _ => 0 := by simp [summable_log_weighted]
theorem mono (hg : summable_log_weighted g) (h : ∀ ℓ, f ℓ ≤ g ℓ) : summable_log_weighted f :=
  ne_top_of_le_ne_top hg (ENNReal.tsum_le_tsum fun ℓ => by gcongr; exact h ℓ)
theorem add (hf : summable_log_weighted f) (hg : summable_log_weighted g) : summable_log_weighted fun ℓ => f ℓ + g ℓ := by
  simp only [summable_log_weighted, mul_add, ENNReal.tsum_add]
  exact ENNReal.add_ne_top.2 ⟨hf, hg⟩
theorem summable_log_weighted_finite_values (hf : summable_log_weighted f) (ℓ : Nat.Primes) : f ℓ ≠ ∞ := fun h => by
  have hl : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have := ENNReal.ne_top_of_tsum_ne_top hf ℓ
  rw [h, ENNReal.mul_top (by simpa using hl)] at this
  exact this rfl
theorem summable_log_weighted_summable (hf : summable_log_weighted f) : Summable fun ℓ : Nat.Primes => Real.log ℓ * (f ℓ).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using
    ENNReal.summable_toReal hf
theorem summable_log_weighted_bounded_product (hf : summable_log_weighted f) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    Summable fun ℓ => w ℓ * (f ℓ).toReal :=
  (hf.summable_log_weighted_summable.mul_left c).of_norm_bounded fun ℓ => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hw ℓ) ENNReal.toReal_nonneg
end summable_log_weighted

namespace adelic_structure
variable {A : adelic_structure}

private theorem rel_from_cols_identity (ℓ : Nat.Primes) (S S' : A.M.Sub Unit) :
    A.local_relation_at_prime ℓ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (sub_equiv_congr S S') =
      (A.pl ℓ).T.rel (A.map_stab ℓ (S ⊔ S')) (A.map_stab ℓ S ⊔ A.map_stab ℓ S') := by
  have : matrix_map_int_to_ring ℚ (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 := by
    ext i (j | j) <;> simp [matrix_map_int_to_ring]
  rw [local_relation_at_prime, this, A.sub_module_cond, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_fromCols]
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

variable (A) in
abbrev product_lattice_type := A.M.Sub Unit × ∀ ℓ, (A.pl ℓ).T.tomatroid_structure_entropy_decomposition_determinant_2.Sub Unit

instance : IsModularLattice A.product_lattice_type where
  sup_inf_le_assoc_of_le {_} b {_} h :=
    ⟨IsModularLattice.sup_inf_le_assoc_of_le b.1 h.1, fun ℓ => IsModularLattice.sup_inf_le_assoc_of_le (b.2 ℓ) (h.2 ℓ)⟩

def delta_object (S : A.M.Sub Unit) : A.product_lattice_type := (S, fun ℓ => A.map_stab ℓ S)

namespace product_lattice_type
def is_unit_of_is_unit_submodule (a : A.product_lattice_type) (ℓ : Nat.Primes) : ℝ≥0∞ := (A.pl ℓ).T.rel (A.map_stab ℓ a.1) (a.2 ℓ)

structure good_function_structure_probabilistic_independence_bounds (a : A.product_lattice_type) : Prop where
  word : A.sub_module_closure_inductive a.1
  le : ∀ ℓ, a.2 ℓ ≤ A.map_stab ℓ a.1
  fin : summable_log_weighted a.is_unit_of_is_unit_submodule

variable {a b : A.product_lattice_type}

theorem embedded_local_weight_zero (S : A.M.Sub Unit) (ℓ : Nat.Primes) : (delta_object S).is_unit_of_is_unit_submodule ℓ = 0 := (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric le_rfl

theorem conv_sub_unit_is_conv_sub {S : A.M.Sub Unit} (h : A.sub_module_closure_inductive S) : (delta_object S).good_function_structure_probabilistic_independence_bounds :=
  ⟨h, fun _ => le_rfl, summable_log_weighted.zero_2.mono fun ℓ => (embedded_local_weight_zero S ℓ).le⟩

theorem conv_sub_val_lemma (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) (ℓ : Nat.Primes) :
    (a ⊔ b).is_unit_of_is_unit_submodule ℓ + (a ⊓ b).is_unit_of_is_unit_submodule ℓ =
      a.is_unit_of_is_unit_submodule ℓ + b.is_unit_of_is_unit_submodule ℓ + (A.pl ℓ).T.rel (A.map_stab ℓ (a.1 ⊔ b.1)) (A.map_stab ℓ a.1 ⊔ A.map_stab ℓ b.1) := by
  have hle : A.map_stab ℓ a.1 ⊔ A.map_stab ℓ b.1 ≤ A.map_stab ℓ (a.1 ⊔ b.1) := (A.map_stab ℓ).mono.le_map_sup _ _
  simp only [is_unit_of_is_unit_submodule, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf, Pi.sup_apply, Pi.inf_apply]
  rw [lattice_map_inf, (A.pl ℓ).T.rel_add (sup_le_sup (ha.le ℓ) (hb.le ℓ)) hle, add_assoc,
    ← (A.pl ℓ).T.rel_modular_law_pair (ha.le ℓ) (hb.le ℓ), add_comm]

variable (d : entropy_structure A)
include d

theorem conv_sub_val_correction_nonneg (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) :
    summable_log_weighted fun ℓ => (A.pl ℓ).T.rel (A.map_stab ℓ (a.1 ⊔ b.1)) (A.map_stab ℓ a.1 ⊔ A.map_stab ℓ b.1) := by
  simp only [← rel_from_cols_identity]
  exact d.summable _ _ (vanishing_product ha.word hb.word)

theorem good_function_structure_probabilistic_independence_bounds.sup_2 (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊔ b).good_function_structure_probabilistic_independence_bounds where
  word := vanishing_sup ha.word hb.word
  le ℓ := (sup_le_sup (ha.le ℓ) (hb.le ℓ)).trans ((A.map_stab ℓ).mono.le_map_sup _ _)
  fin := ((ha.fin.add hb.fin).add (conv_sub_val_correction_nonneg d ha hb)).mono fun ℓ =>
    le_self_add.trans (conv_sub_val_lemma ha hb ℓ).le

theorem good_function_structure_probabilistic_independence_bounds.combine_x (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) : (a ⊓ b).good_function_structure_probabilistic_independence_bounds where
  word := vanishing_inter ha.word hb.word
  le ℓ := (inf_le_inf (ha.le ℓ) (hb.le ℓ)).trans (lattice_map_inf ℓ _ _).ge
  fin := ((ha.fin.add hb.fin).add (conv_sub_val_correction_nonneg d ha hb)).mono fun ℓ =>
    le_add_self.trans (conv_sub_val_lemma ha hb ℓ).le

theorem conv_sub_weighted_val_identity (ha : a.good_function_structure_probabilistic_independence_bounds) (hb : b.good_function_structure_probabilistic_independence_bounds) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    ∑' ℓ, w ℓ * ((a ⊔ b).is_unit_of_is_unit_submodule ℓ).toReal + ∑' ℓ, w ℓ * ((a ⊓ b).is_unit_of_is_unit_submodule ℓ).toReal =
      ∑' ℓ, w ℓ * (a.is_unit_of_is_unit_submodule ℓ).toReal + ∑' ℓ, w ℓ * (b.is_unit_of_is_unit_submodule ℓ).toReal + ∑' ℓ, w ℓ * A.prime_join_defect ℓ a.1 b.1 := by
  have hs := conv_sub_val_correction_nonneg d ha hb
  rw [← ((ha.sup_2 d hb).fin.summable_log_weighted_bounded_product hw).tsum_add ((ha.combine_x d hb).fin.summable_log_weighted_bounded_product hw),
    ← (ha.fin.summable_log_weighted_bounded_product hw).tsum_add (hb.fin.summable_log_weighted_bounded_product hw)]
  refine Eq.trans (tsum_congr fun ℓ => ?_)
    (((ha.fin.summable_log_weighted_bounded_product hw).add (hb.fin.summable_log_weighted_bounded_product hw)).tsum_add (hs.summable_log_weighted_bounded_product hw))
  rw [← mul_add, ← ENNReal.toReal_add ((ha.sup_2 d hb).fin.summable_log_weighted_finite_values ℓ) ((ha.combine_x d hb).fin.summable_log_weighted_finite_values ℓ),
    conv_sub_val_lemma ha hb, ENNReal.toReal_add ((ha.fin.add hb.fin).summable_log_weighted_finite_values ℓ) (hs.summable_log_weighted_finite_values ℓ),
    ENNReal.toReal_add (ha.fin.summable_log_weighted_finite_values ℓ) (hb.fin.summable_log_weighted_finite_values ℓ), mul_add, mul_add]
  rfl
end product_lattice_type

variable {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}

theorem conv_sub_bot_is_bot : delta_object (⊥ : A.M.Sub Unit) = ⊥ := Prod.ext rfl (funext fun ℓ => lattice_map_bot_is_bot ℓ)

theorem conv_sub_monotone : Monotone (delta_object : A.M.Sub Unit → A.product_lattice_type) := fun _ _ h => ⟨h, fun ℓ => (A.map_stab ℓ).mono h⟩

theorem conv_sub_of_supported_family (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) : ideal_norm_height_bounds.antitone_bounded_sequence r fun j => delta_object (Y j) :=
  ⟨conv_sub_monotone.comp_antitone hY.anti, fun j => conv_sub_monotone (hY.top j), fun j hj => by rw [hY.bot j hj, conv_sub_bot_is_bot]⟩

def conv_sub_convolution (r : ℕ) (Y Z : ℤ → A.M.Sub Unit) (i : ℤ) : A.product_lattice_type :=
  ideal_norm_height_bounds.conv r (fun j => delta_object (Y j)) (fun j => delta_object (Z j)) i

theorem conv_sub_conv_fst (i : ℤ) : (conv_sub_convolution r Y Z i).1 = ideal_norm_height_bounds.conv r Y Z i :=
  Finset.apply_sup_eq_sup_comp (fun a : A.product_lattice_type => a.1) (fun _ _ => rfl) rfl

theorem conv_sub_conv_snd (i : ℤ) (ℓ : Nat.Primes) :
    (conv_sub_convolution r Y Z i).2 ℓ = (Finset.Icc (-(r : ℤ)) r).sup fun j => A.map_stab ℓ (Y j ⊓ Z (i - j)) := by
  simp only [lattice_map_inf]
  exact Finset.apply_sup_eq_sup_comp (fun a : A.product_lattice_type => a.2 ℓ) (fun _ _ => rfl) rfl

theorem index_well_defined (d : entropy_structure A) (h : ∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j)) (i : ℤ) : (conv_sub_convolution r Y Z i).good_function_structure_probabilistic_independence_bounds := by
  unfold conv_sub_convolution ideal_norm_height_bounds.conv
  exact Finset.sup_induction (conv_sub_bot_is_bot ▸ product_lattice_type.conv_sub_unit_is_conv_sub bot_vanishing) (fun _ ha _ hb => product_lattice_type.good_function_structure_probabilistic_independence_bounds.sup_2 d ha hb)
    fun j _ => (product_lattice_type.conv_sub_unit_is_conv_sub (h j).1).combine_x d (product_lattice_type.conv_sub_unit_is_conv_sub (h (i - j)).2)

theorem conv_sub_conv_main_inequality (d : entropy_structure A) (hY : ideal_norm_height_bounds.antitone_bounded_sequence r Y) (morphism_evaluation_at_points : ideal_norm_height_bounds.antitone_bounded_sequence r Z) {q : ℕ}
    (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r)) (h : ∀ j, A.sub_module_closure_inductive (Y j) ∧ A.sub_module_closure_inductive (Z j))
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    {e : ℝ} (hχ : ∀ S S', A.sub_module_closure_inductive S → A.sub_module_closure_inductive S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.prime_join_defect ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) +
        ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), ∑' ℓ, w ℓ * ((conv_sub_convolution r Y Z i).is_unit_of_is_unit_submodule ℓ).toReal - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Finset.Ioc (-(2 * r : ℤ)) (2 * r), χ (ideal_norm_height_bounds.conv r Y Z i) := by
  have key := ideal_norm_height_bounds.conv_subadditivity_inequality (conv_sub_of_supported_family hY) (conv_sub_of_supported_family morphism_evaluation_at_points) hq (congrArg delta_object h0) product_lattice_type.good_function_structure_probabilistic_independence_bounds
    (fun j => ⟨product_lattice_type.conv_sub_unit_is_conv_sub (h j).1, product_lattice_type.conv_sub_unit_is_conv_sub (h j).2⟩) (fun _ _ => product_lattice_type.good_function_structure_probabilistic_independence_bounds.sup_2 d)
    (fun _ _ => product_lattice_type.good_function_structure_probabilistic_independence_bounds.combine_x d) (fun a => χ a.1 - ∑' ℓ, w ℓ * (a.is_unit_of_is_unit_submodule ℓ).toReal)
    (by rw [← conv_sub_bot_is_bot]; simp only [product_lattice_type.embedded_local_weight_zero]; simpa [delta_object] using h₀) e fun a b ha hb => by
      have := hχ _ _ ha.word hb.word
      have := product_lattice_type.conv_sub_weighted_val_identity d ha hb hw
      simp only [Prod.fst_sup, Prod.fst_inf]
      linarith
  simp only [product_lattice_type.embedded_local_weight_zero, ENNReal.toReal_zero, mul_zero, tsum_zero, sub_zero, Finset.sum_sub_distrib] at key
  simp only [← conv_sub_conv_fst]
  exact sub_le_iff_le_add.2 (by have := sub_le_iff_le_add.1 key; simp only [conv_sub_convolution, delta_object] at this ⊢; linarith)

end adelic_structure
end entropy_decomposition_determinant
