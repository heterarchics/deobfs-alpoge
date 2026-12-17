import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.log_space_fundamental_domain
import Proofs.real_place_product_def

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private abbrev cone_fractional_ideal_elements (S : FractionalIdeal (𝓞 K)⁰ K) :=
  {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}

private abbrev nonzero_fractional_ideal_elements (S : FractionalIdeal (𝓞 K)⁰ K) := {b : K // b ∈ S ∧ b ≠ 0}

omit [NumberField K] in
private theorem unit_mul_preserves_ideal (S : FractionalIdeal (𝓞 K)⁰ K) (ε : (𝓞 K)ˣ) {a : K} (ha : a ∈ S) :
    (ε : K) * a ∈ S := by
  have h := (S : Submodule (𝓞 K) K).smul_mem (ε : 𝓞 K) ha
  rwa [Algebra.smul_def] at h

omit [NumberField K] in
private theorem unit_smul_mixed_embedding (u : (𝓞 K)ˣ) (x : K) :
    u • mixedEmbedding K x = mixedEmbedding K ((u : K) * x) := by
  rw [mixedEmbedding.unitSMul_smul, map_mul]

private theorem fundamental_cone_implies_nonzero {a : K}
    (h : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) : a ≠ 0 := by
  intro h0
  subst h0
  exact (mixedEmbedding.fundamentalCone.norm_pos_of_mem h).ne' (by simp)

omit [NumberField K] in
private theorem unit_ratio_cancellation {a0 a : K} {ε ε0 : (𝓞 K)ˣ} (h : (ε0 : K) * a0 = ε * a) :
    ((ε⁻¹ * ε0 : (𝓞 K)ˣ) : K) * a0 = a := by
  rw [NumberField.Units.coe_mul, mul_assoc, h, ← mul_assoc, ← NumberField.Units.coe_mul,
    inv_mul_cancel, NumberField.Units.coe_one, one_mul]

omit [NumberField K] in
private theorem unit_coe_mul_cancel (a0 : K) (ε0 ζ : (𝓞 K)ˣ) :
    ((ε0 * ζ⁻¹ : (𝓞 K)ˣ) : K) * ((ζ : K) * a0) = ε0 * a0 := by
  rw [NumberField.Units.coe_mul, mul_assoc, ← mul_assoc (((ζ⁻¹ : (𝓞 K)ˣ)) : K),
    ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one, one_mul]

private theorem ratio_is_torsion {a0 a : K}
    (ha0 : mixedEmbedding K a0 ∈ mixedEmbedding.fundamentalCone K)
    (ha : mixedEmbedding K a ∈ mixedEmbedding.fundamentalCone K) {ε ε0 : (𝓞 K)ˣ}
    (h : (ε0 : K) * a0 = ε * a) : ε⁻¹ * ε0 ∈ torsion K := by
  rw [← mixedEmbedding.fundamentalCone.unit_smul_mem_iff_mem_torsion ha0, unit_smul_mixed_embedding,
    unit_ratio_cancellation h]
  exact ha

private theorem exists_unit_times_cone_element (S : FractionalIdeal (𝓞 K)⁰ K) (b : nonzero_fractional_ideal_elements S) :
    ∃ p : cone_fractional_ideal_elements S × (𝓞 K)ˣ, ((p.2 : K) * p.1) = b := by
  obtain ⟨h_lin_indep_2, corollary_Q⟩ := b.2
  have hn : mixedEmbedding.norm (mixedEmbedding K (b : K)) ≠ 0 := by
    rw [Ne, mixedEmbedding.norm_eq_zero_iff' ⟨(b : K), rfl⟩, map_eq_zero]
    exact corollary_Q
  obtain ⟨u, hu⟩ := mixedEmbedding.fundamentalCone.exists_unit_smul_mem hn
  rw [unit_smul_mixed_embedding] at hu
  refine ⟨(⟨(u : K) * b, unit_mul_preserves_ideal S u h_lin_indep_2, hu⟩, u⁻¹), ?_⟩
  change ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : K) * b) = b
  rw [← mul_assoc, ← NumberField.Units.coe_mul, inv_mul_cancel, NumberField.Units.coe_one,
    one_mul]

private def mk_nonzero_ideal_elem (S : FractionalIdeal (𝓞 K)⁰ K) (p : cone_fractional_ideal_elements S × (𝓞 K)ˣ) : nonzero_fractional_ideal_elements S :=
  ⟨(p.2 : K) * p.1, unit_mul_preserves_ideal S p.2 p.1.2.1,
    mul_ne_zero (NumberField.Units.coe_ne_zero _) (fundamental_cone_implies_nonzero p.1.2.2)⟩

private def equiv_fwd (S : FractionalIdeal (𝓞 K)⁰ K) (g : nonzero_fractional_ideal_elements S → cone_fractional_ideal_elements S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) (p : cone_fractional_ideal_elements S × (𝓞 K)ˣ) :
    nonzero_fractional_ideal_elements S × torsion K :=
  (mk_nonzero_ideal_elem S p, ⟨p.2⁻¹ * (g (mk_nonzero_ideal_elem S p)).2,
    ratio_is_torsion (g (mk_nonzero_ideal_elem S p)).1.2.2 p.1.2.2 (hg (mk_nonzero_ideal_elem S p))⟩)

private def equiv_inv_mellin_transform_zeta (S : FractionalIdeal (𝓞 K)⁰ K) (g : nonzero_fractional_ideal_elements S → cone_fractional_ideal_elements S × (𝓞 K)ˣ)
    (q : nonzero_fractional_ideal_elements S × torsion K) : cone_fractional_ideal_elements S × (𝓞 K)ˣ :=
  (⟨((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1, unit_mul_preserves_ideal S _ (g q.1).1.2.1, by
      rw [← unit_smul_mixed_embedding]
      exact mixedEmbedding.fundamentalCone.torsion_smul_mem_of_mem (g q.1).1.2.2 q.2.2⟩,
    (g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹)

omit [NumberField K] in
private theorem unit_mul_inv_mul_eq (ε ε0 : (𝓞 K)ˣ) : ε0 * (ε⁻¹ * ε0)⁻¹ = ε := by group

omit [NumberField K] in
private theorem unit_inv_mul_eq (ζ ε0 : (𝓞 K)ˣ) : (ε0 * ζ⁻¹)⁻¹ * ε0 = ζ := by group

private def equiv_cone_units_to_ideal_torsion (S : FractionalIdeal (𝓞 K)⁰ K) (g : nonzero_fractional_ideal_elements S → cone_fractional_ideal_elements S × (𝓞 K)ˣ)
    (hg : ∀ b, ((g b).2 : K) * (g b).1 = b) : cone_fractional_ideal_elements S × (𝓞 K)ˣ ≃ nonzero_fractional_ideal_elements S × torsion K where
  toFun := equiv_fwd S g hg
  invFun := equiv_inv_mellin_transform_zeta S g
  left_inv p := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · exact unit_ratio_cancellation (hg (mk_nonzero_ideal_elem S p))
    · exact unit_mul_inv_mul_eq p.2 (g (mk_nonzero_ideal_elem S p)).2
  right_inv q := by
    have h1 : mk_nonzero_ideal_elem S (equiv_inv_mellin_transform_zeta S g q) = q.1 := by
      apply Subtype.ext
      change (((g q.1).2 * (q.2 : (𝓞 K)ˣ)⁻¹ : (𝓞 K)ˣ) : K) * (((q.2 : (𝓞 K)ˣ) : K) * (g q.1).1) = q.1
      rw [unit_coe_mul_cancel, hg]
    refine Prod.ext h1 (Subtype.ext ?_)
    change (equiv_inv_mellin_transform_zeta S g q).2⁻¹ * (g (mk_nonzero_ideal_elem S (equiv_inv_mellin_transform_zeta S g q))).2 = (q.2 : (𝓞 K)ˣ)
    rw [h1]
    exact unit_inv_mul_eq _ _

theorem sum_reindex_torsion (S : FractionalIdeal (𝓞 K)⁰ K) (F : K → ENNReal) :
    ((torsionOrder K : ℕ) : ENNReal) * ∑' b : {b : K // b ∈ S ∧ b ≠ 0}, F b =
      ∑' a : {x : K // x ∈ (S : Set K) ∧ mixedEmbedding K x ∈ mixedEmbedding.fundamentalCone K}, ∑' ε : (𝓞 K)ˣ, F ((ε : K) * a) := by
  classical
  choose g hg using exists_unit_times_cone_element S
  have : Fintype (torsion K) := Fintype.ofFinite _
  have opaque_X_property_from_group_data : ∀ b : nonzero_fractional_ideal_elements S, ∑' _ : torsion K, F (b : K) = ((torsionOrder K : ℕ) : ENNReal) * F b := by
    intro b
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, torsionOrder,
      Nat.card_eq_fintype_card]
  calc ((torsionOrder K : ℕ) : ENNReal) * ∑' b : nonzero_fractional_ideal_elements S, F b
      = ∑' b : nonzero_fractional_ideal_elements S, ∑' _ : torsion K, F (b : K) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun b => (opaque_X_property_from_group_data b).symm
    _ = ∑' q : nonzero_fractional_ideal_elements S × torsion K, F (q.1 : K) :=
        (ENNReal.tsum_prod' (f := fun q : nonzero_fractional_ideal_elements S × torsion K => F (q.1 : K))).symm
    _ = ∑' p : cone_fractional_ideal_elements S × (𝓞 K)ˣ, F ((p.2 : K) * p.1) :=
        ((equiv_cone_units_to_ideal_torsion S g hg).tsum_eq (fun q : nonzero_fractional_ideal_elements S × torsion K => F (q.1 : K))).symm
    _ = _ := ENNReal.tsum_prod' (f := fun p : cone_fractional_ideal_elements S × (𝓞 K)ˣ => F ((p.2 : K) * p.1))

end mellin_transform_zeta

end invariant_function_structure
