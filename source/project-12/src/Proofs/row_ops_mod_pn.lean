module

public import Proofs.minkowski_frobenius_defs

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
open normed_smul_metric_space probabilistic_independence_bounds Function

variable {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section uniform_random_variable
variable {R : Type} [CommRing R] [Fintype R] {E : σ → product_finite_type → R}

theorem independence_add_left (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_3 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    uniform_random_variable fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  obtain ⟨β, rfl⟩ := hβ
  let e : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (β * x α + χ * x γ)
      invFun := fun y => update y α (↑β⁻¹ * (y α - χ * y γ))
      left_inv := fun x => by simp [update_of_ne kernel_nonzero_3.symm]
      right_inv := fun y => by simp [update_of_ne kernel_nonzero_3.symm] }
  convert hE.comp (equiv_preserves_independence_probabilistic_independence_bounds e) using 1
  funext ω δ
  exact apply_update (fun _ (Z : product_finite_type → R) => Z ω) E α _ δ

theorem pair_independent (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_3 : α ≠ γ) : uniform_random_variable fun ω => (E α ω, E γ ω) :=
  hE.comp (surj_hom_preserves_independence ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨update (fun _ => x.2) α x.1, by simp [update_of_ne kernel_nonzero_3.symm]⟩)
end uniform_random_variable

section valuation_subring_residue_field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem gen_sub_iterate {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduce_mod_p_measure_minkowski_constructions β = reduce_mod_p_measure_minkowski_constructions χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem decompose_mod_pn_via_val (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduce_mod_p_measure_minkowski_constructions χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [reduce_mod_p_measure_minkowski_constructions, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

theorem distinct_vals_are_unit_mod_pn {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  have norm_monotone_divisibility : ¬ (p : ℤ) ∣ t.val - s.val := fun d => h (by
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).2 d)
  have := (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by
    rw [Nat.cast_pow]
    exact (prime.irreducible.coprime_iff_not_dvd.2 norm_monotone_divisibility).pow_left)
  simpa using this
end valuation_subring_residue_field

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)}

def row_add_scaled (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : product_finite_type) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def span_single (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → product_finite_type → ZMod (p ^ n) :=
  update E α (row_add_scaled E α γ s)
def row_update_pair (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → product_finite_type → ZMod (p ^ n) :=
  update (span_single E α γ s) γ (row_add_scaled E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem row_update_single_expanded (s : ZMod p) : span_single E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  simp only [one_mul]
  rfl

theorem row_update_pair_expanded (kernel_nonzero_3 : α ≠ γ) (s t : ZMod p) : row_update_pair E α γ s t = update (span_single E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * span_single E α γ s γ ω + 1 * span_single E α γ s α ω := by
  rw [row_update_pair]
  congr 1
  funext ω
  simp only [span_single, row_add_scaled, update_self, update_of_ne kernel_nonzero_3.symm]
  ring

theorem row_update_pair_swap_symmetry (kernel_nonzero_3 : α ≠ γ) (s t : ZMod p) : row_update_pair E α γ t s ∘ Equiv.swap α γ = row_update_pair E α γ s t := by
  funext δ
  rcases eq_or_ne δ α with rfl | hα
  · simp [row_update_pair, span_single, update_of_ne kernel_nonzero_3]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp [row_update_pair, span_single, update_of_ne kernel_nonzero_3]
  · simp [row_update_pair, span_single, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_3 : α ≠ γ)
include hE kernel_nonzero_3

omit [Fact p.Prime] in
theorem single_row_update_preserves_independence (s : ZMod p) : uniform_random_variable fun ω δ => span_single E α γ s δ ω :=
  row_update_single_expanded (E := E) s ▸ independence_add_left hE kernel_nonzero_3 isUnit_one _

theorem swap_pairing_independence {s t : ZMod p} (h : s ≠ t) : uniform_random_variable fun ω δ => row_update_pair E α γ s t δ ω :=
  row_update_pair_expanded (E := E) kernel_nonzero_3 s t ▸ independence_add_left (single_row_update_preserves_independence hE kernel_nonzero_3 s) kernel_nonzero_3.symm (distinct_vals_are_unit_mod_pn h) _

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem comb_invariant_under_row_op {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, tag_of (fun j => w (α, l, j)) m ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using 𝒥.eval_succ_poly E w α γ β χ 0 kernel_nonzero_3 hE h

theorem comb_invariant_row_op_equals_single_update {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, tag_of (fun j => w (α, l, j)) (m + 1) ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (span_single E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← 𝒥.eval_succ_poly (span_single E α γ s) w α γ β χ' 1 kernel_nonzero_3 (single_row_update_preserves_independence hE kernel_nonzero_3 s) h, span_single, update_idem]
  congr 2
  funext ω
  simp only [hs, row_add_scaled, update_self, update_of_ne kernel_nonzero_3.symm, Fin.val_one, pow_one]
  ring

theorem comb_invariant_single_row_update (s : ZMod p) (h : ∀ l m, tag_of (fun j => w (α, l, j)) m ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (span_single E α γ s) w = 𝒥.comb E w := by
  rw [row_update_single_expanded, comb_invariant_under_row_op hE kernel_nonzero_3 𝒥 isUnit_one _ h]

theorem comb_invariant_under_swap {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m) :
    𝒥.comb (span_single E α γ s) w = 𝒥.comb (row_update_pair E α γ s t) w := by
  rw [row_update_pair_expanded kernel_nonzero_3, comb_invariant_under_row_op (single_row_update_preserves_independence hE kernel_nonzero_3 s) kernel_nonzero_3.symm 𝒥 (distinct_vals_are_unit_mod_pn hst) _ h]

theorem comb_swap_symmetry {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m) :
    𝒥.comb (span_single E α γ t) w = 𝒥.comb (row_update_pair E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  rw [comb_invariant_under_swap hE kernel_nonzero_3 𝒥 hst.symm h, ← row_update_pair_swap_symmetry kernel_nonzero_3 s t]
  exact 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (swap_pairing_independence hE kernel_nonzero_3 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
