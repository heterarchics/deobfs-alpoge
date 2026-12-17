module

public import Proofs.vandermonde_row_invariance
public import Proofs.asymptotic_relation_properties
public import Proofs.independent_rename_partition
public import Proofs.independent_uniform_measure

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open entropy_decomposition_determinant.probabilistic_independence_bounds (eventually_identity_linear_equiv_subgroup uniform_random_variable product_finite_type transfer_structure_congruence single_finsupp_probabilistic_independence_bounds finsupp_zmod_p_pow)

namespace unipotent_linear_equiv

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def unipotent_linear_map (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem unipotent_linear_map_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    unipotent_linear_map a f x = x + ∑ k, f k x • a k := by
  simp [unipotent_linear_map]

theorem unipotent_map_composition {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : unipotent_linear_map a f (unipotent_linear_map b f x) = unipotent_linear_map (a + b) f x := by
  simp only [unipotent_linear_map_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem unipotent_map_zero_is_identity (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : unipotent_linear_map 0 f x = x := by
  simp [unipotent_linear_map_apply]

def rel_update (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (unipotent_linear_map a f) (unipotent_linear_map (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, unipotent_map_composition (fun j k => by simp [h]), add_neg_cancel, unipotent_map_zero_is_identity]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, unipotent_map_composition h, neg_add_cancel, unipotent_map_zero_is_identity]; rfl)

def unipotent_equiv_with_finiteness (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : eventually_identity_linear_equiv_subgroup R :=
  ⟨rel_update a f h, hf.mono fun n hn => by simp [rel_update, unipotent_linear_map_apply, hn]⟩

theorem unipotent_equiv_apply_formula (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (unipotent_equiv_with_finiteness a f h hf).1 x = x + ∑ k, f k x • a k :=
  unipotent_linear_map_apply a f x

theorem unipotent_equiv_preserves_zero_coefficient (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (unipotent_equiv_with_finiteness a f h hf).1 x 0 = x 0 := by
  rw [unipotent_equiv_apply_formula]
  simp [ha]

theorem exists_power_r_divisors [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (cons_le_sum_pairs : ∀ k, v k 0 = 0)
    (psi_zero_eq : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (h_compact_support : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : eventually_identity_linear_equiv_subgroup R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [h_compact_support]
  let E₁ := unipotent_equiv_with_finiteness v f h1 hf1
  let E₂ := unipotent_equiv_with_finiteness (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, unipotent_equiv_preserves_zero_coefficient _ _ _ _ (fun k => by simp [hc0 k]),
      unipotent_equiv_preserves_zero_coefficient _ _ _ _ cons_le_sum_pairs]
  · rw [hmul, unipotent_equiv_apply_formula, unipotent_equiv_apply_formula]
    simp [f, psi_zero_eq, hc0]
  · rw [hmul, unipotent_equiv_apply_formula, unipotent_equiv_apply_formula]
    simp [f, Finsupp.single_apply, hc.eq_iff, h_compact_support, hd]

theorem surjective_finite_map_attains_value {Γ : Type} [Fintype Γ] {E : product_finite_type → Γ} (h : uniform_random_variable E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra kernel_nonzero_2
  push Not at kernel_nonzero_2
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => kernel_nonzero_2 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [entropy_decomposition_determinant.probabilistic_independence_bounds.probability_x, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem index_is_positive_and_bounded (A : Type) [Fintype A] (k : A) : 0 < decode_node A k ∧ decode_node A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem hyp_membership_iff_zero_at_zero {p m : ℕ} (x : finsupp_zmod_p_pow p m) : x ∈ entropy_decomposition_determinant.module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 ↔ x 0 = 0 := by
  have : entropy_decomposition_determinant.module_map_teichmuller.hyp (1 : transfer_structure_congruence p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl h_last_bound_3 => hl (h_last_bound_3 ▸ h0)⟩

end unipotent_linear_equiv

theorem linear_combination_preserves_vandermonde_witt_vector_fundamentals_3 : unipotent_linear_equiv := by
  intro p _ m A A' _ _ _ _ Z L _ h_intro_11
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := unipotent_linear_equiv.surjective_finite_map_attains_value h_intro_11 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => decode_node A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (decode_node A).injective (by simpa [c] using h)
  have hA := unipotent_linear_equiv.index_is_positive_and_bounded A
  have hA' := unipotent_linear_equiv.index_is_positive_and_bounded A'
  have hermitian_matrix_eq : ∀ j k, decode_node A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have decode_ne_c : ∀ β k, decode_node A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, h_house_bound_10, hS⟩ := unipotent_linear_equiv.exists_power_r_divisors (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (decode_node A k) 1) (fun j => Finsupp.lapply (decode_node A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hermitian_matrix_eq j k]) (fun j k => by simp [Ne.symm (hermitian_matrix_eq j k)])
    (fun j k => by simp [Finsupp.single_apply, (decode_node A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (decode_node A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (decode_node A' β)
  have boolean_component_weight : ∀ k l, (∀ β, decode_node A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (decode_node A' β) := fun j x => by simp [ψ]
  have v_none_eq_x : ∀ k β, v k (decode_node A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (decode_node A').injective.eq_iff]
  have h_decode_nonzero : ∀ β, decode_node A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, valuation_subring_integral, h_one_le_t_pow_2, hT⟩ := unipotent_linear_equiv.exists_power_r_divisors v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => boolean_component_weight k 0 h_decode_nonzero)
    (fun j => by simp [hψ, h_decode_nonzero])
    (fun j k => boolean_component_weight j _ fun β => decode_ne_c β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (decode_ne_c β k)])
    (fun j k => by
      rw [hψ]
      simp only [v_none_eq_x, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ decode_node A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have term_nairsn : ∀ k, S.1.symm (Finsupp.single (decode_node A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have h_symm_zero : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, valuation_subring_integral, h_symm_zero]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 h_house_bound_10.symm, h_one_le_t_pow_2]
  · ext x
    simp only [entropy_decomposition_determinant.module_map_teichmuller.cyclic_permutation, Submodule.mem_map, unipotent_linear_equiv.hyp_membership_iff_zero_at_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [term_nairsn, hT]

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
