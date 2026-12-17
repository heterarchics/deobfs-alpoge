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

theorem independence_add_right (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_2 : α ≠ γ) {β : R} (hβ : IsUnit β) (χ : R) :
    uniform_random_variable fun ω δ => update E α (fun ω => β * E α ω + χ * E γ ω) δ ω := by
  rcases hβ with ⟨u, rfl⟩
  have h_intro_40 : γ ≠ α := kernel_nonzero_2.symm
  let sh : (σ → R) ≃ (σ → R) :=
    { toFun := fun x => update x α (↑u * x α + χ * x γ)
      invFun := fun y => update y α (↑u⁻¹ * (y α - χ * y γ))
      left_inv := fun x => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_intro_40]
      right_inv := fun y => funext fun δ => by by_cases hδ : δ = α <;> simp [hδ, h_intro_40] }
  convert hE.comp (equiv_is_valid sh) using 1
  funext ω δ
  by_cases hδ : δ = α <;> simp [sh, hδ]

theorem equidistributed_pair_iff (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_2 : α ≠ γ) : uniform_random_variable fun ω => (E α ω, E γ ω) := by
  exact hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ => R) α).prod (Pi.evalAddMonoidHom (fun _ => R) γ))
    fun x => ⟨fun δ => if δ = α then x.1 else x.2, Prod.ext (by simp) (by simp [kernel_nonzero_2.symm])⟩)
end uniform_random_variable

section valuation_subring_residue_field
variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

theorem iterate_shift_by_k {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * reduce_mod_p_measure_minkowski_constructions β = reduce_mod_p_measure_minkowski_constructions χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  unfold reduce_mod_p_measure_minkowski_constructions at h
  have infimum_related_value : ((β.val * s.val : ℕ) : ZMod p) = ((χ.val : ℕ) : ZMod p) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val s, mul_comm]; exact h
  obtain ⟨k, hk⟩ := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 infimum_related_value)
  refine ⟨(k : ZMod (p ^ n)), ?_⟩
  have hk' := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val] at hk'
  linear_combination hk'

theorem zmod_unit_lift (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (reduce_mod_p_measure_minkowski_constructions χ).val + p * χ' := by
  refine ⟨((χ.val / p : ℕ) : ZMod (p ^ n)), ?_⟩
  rw [reduce_mod_p_measure_minkowski_constructions, ZMod.val_natCast, one_mul]
  conv_lhs => rw [← ZMod.natCast_zmod_val χ, ← Nat.mod_add_div χ.val p]
  push_cast; ring

theorem distinct_zmod_diff_is_unit {s t : ZMod p} (h : s ≠ t) : IsUnit ((t.val : ZMod (p ^ n)) - s.val) := by
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.1 Fact.out).irreducible
  have norm_monotone_divisibility : ¬ (p : ℤ) ∣ (t.val : ℤ) - s.val := fun d => h <| Eq.symm <| sub_eq_zero.1 <| by
    simpa only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 d
  have hcop : IsCoprime ((p : ℤ) ^ n) ((t.val : ℤ) - s.val) := ((Irreducible.coprime_iff_not_dvd hirr).2 norm_monotone_divisibility).pow_left
  simpa only [Int.cast_sub, Int.cast_natCast] using
    (ZMod.coe_int_isUnit_iff_isCoprime ((t.val : ℤ) - s.val) (p ^ n)).2 (by rwa [Nat.cast_pow])
end valuation_subring_residue_field

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {E : σ → product_finite_type → ZMod (p ^ n)}

def row_add_scaled (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : product_finite_type) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def span_single (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → product_finite_type → ZMod (p ^ n) :=
  update E α (row_add_scaled E α γ s)
def row_update_pair (E : σ → product_finite_type → ZMod (p ^ n)) (α γ : σ) (s t : ZMod p) : σ → product_finite_type → ZMod (p ^ n) :=
  update (span_single E α γ s) γ (row_add_scaled E α γ t)

section Algebra
omit [Fintype σ] [Fact p.Prime] [NeZero p]

theorem as_update_row_ops_weighted_comb_2 (s : ZMod p) : span_single E α γ s = update E α fun ω => 1 * E α ω + s.val * E γ ω := by
  unfold span_single row_add_scaled
  simp only [one_mul]

theorem as_update_row_ops_weighted_comb_3 (kernel_nonzero_2 : α ≠ γ) (s t : ZMod p) : row_update_pair E α γ s t = update (span_single E α γ s) γ
    fun ω => ((t.val : ZMod (p ^ n)) - s.val) * span_single E α γ s γ ω + 1 * span_single E α γ s α ω := by
  unfold row_update_pair; congr 1; ext ω
  simp only [span_single, row_add_scaled, update_self, update_of_ne kernel_nonzero_2.symm]
  ring

theorem swap_symmetry_row_ops_weighted_comb_2 (kernel_nonzero_2 : α ≠ γ) (s t : ZMod p) : row_update_pair E α γ t s ∘ Equiv.swap α γ = row_update_pair E α γ s t := by
  funext δ
  by_cases hα : δ = α
  · subst hα; simp [row_update_pair, span_single, update_of_ne kernel_nonzero_2]
  by_cases hγ : δ = γ
  · subst hγ; simp [row_update_pair, span_single, update_of_ne kernel_nonzero_2]
  simp [row_update_pair, span_single, Equiv.swap_apply_of_ne_of_ne hα hγ, update_of_ne hα, update_of_ne hγ]
end Algebra

variable (hE : uniform_random_variable fun ω δ => E δ ω) (kernel_nonzero_2 : α ≠ γ)
include hE kernel_nonzero_2

omit [Fact p.Prime] in
theorem single_update_comb_eq (s : ZMod p) : uniform_random_variable fun ω δ => span_single E α γ s δ ω := by
  rw [as_update_row_ops_weighted_comb_2 (E := E) s]; exact independence_add_right hE kernel_nonzero_2 isUnit_one _

theorem double_update_comb_eq {s t : ZMod p} (h : s ≠ t) : uniform_random_variable fun ω δ => row_update_pair E α γ s t δ ω := by
  rw [as_update_row_ops_weighted_comb_3 (E := E) kernel_nonzero_2 s t]; exact independence_add_right (single_update_comb_eq hE kernel_nonzero_2 s) kernel_nonzero_2.symm (distinct_zmod_diff_is_unit h) _

variable {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {η : ℝ} {Λ : Finset ℝ} (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) {w : σ × Λ × Fin n → ℝ≥0}

theorem unit_coefficient_update_invariance {β : ZMod (p ^ n)} (hβ : IsUnit β) (χ : ZMod (p ^ n))
    (h : ∀ l m, tag_of (fun j => w (α, l, j)) m ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb E w := by
  rcases hβ with ⟨u, rfl⟩
  simpa using 𝒥.rel_update E w α γ u χ 0 kernel_nonzero_2 hE h

theorem decomposed_coefficient_update_eq_single {β χ χ' : ZMod (p ^ n)} (hβ : IsUnit β) {s : ZMod p} (hs : χ = β * s.val + p * χ')
    (h : ∀ l m, tag_of (fun j => w (α, l, j)) (m + 1) ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = 𝒥.comb (span_single E α γ s) w := by
  rcases hβ with ⟨u, rfl⟩
  have key := 𝒥.rel_update (span_single E α γ s) w α γ u χ' 1 kernel_nonzero_2 (single_update_comb_eq hE kernel_nonzero_2 s) h
  rw [← key, span_single, update_idem]
  congr 2; ext ω
  rw [hs]; simp only [row_add_scaled, update_self, update_of_ne kernel_nonzero_2.symm, Fin.val_one, pow_one]; ring

theorem single_update_comb_invariance_weighted (s : ZMod p) (h : ∀ l m, tag_of (fun j => w (α, l, j)) m ≤ tag_of (fun j => w (γ, l, j)) m) :
    𝒥.comb (span_single E α γ s) w = 𝒥.comb E w := by
  have := unit_coefficient_update_invariance hE kernel_nonzero_2 𝒥 isUnit_one (s.val : ZMod (p ^ n)) h
  rwa [← as_update_row_ops_weighted_comb_2] at this

theorem double_update_eq_single_under_reversed_weight {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m) :
    𝒥.comb (span_single E α γ s) w = 𝒥.comb (row_update_pair E α γ s t) w := by
  rw [as_update_row_ops_weighted_comb_3 kernel_nonzero_2]; exact (unit_coefficient_update_invariance (single_update_comb_eq hE kernel_nonzero_2 s) kernel_nonzero_2.symm 𝒥 (distinct_zmod_diff_is_unit hst) 1 h).symm

theorem double_update_swap_symmetry {s t : ZMod p} (hst : s ≠ t)
    (h : ∀ l m, tag_of (fun j => w (γ, l, j)) m ≤ tag_of (fun j => w (α, l, j)) m) :
    𝒥.comb (span_single E α γ t) w = 𝒥.comb (row_update_pair E α γ s t) fun q => w (Equiv.swap α γ q.1, q.2) := by
  have hsub := 𝒥.sub _ (Equiv.swap α γ).toEmbedding w (double_update_comb_eq hE kernel_nonzero_2 hst.symm) fun q hq =>
    absurd ((Equiv.swap α γ).surjective q.1) hq
  rw [double_update_eq_single_under_reversed_weight hE kernel_nonzero_2 𝒥 hst.symm h, hsub]; simp only [Equiv.coe_toEmbedding]; rw [swap_symmetry_row_ops_weighted_comb_2 kernel_nonzero_2 s t]

end entropy_decomposition_determinant.measure_minkowski_constructions.row_ops_weighted_comb
