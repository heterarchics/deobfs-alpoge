import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

section Jacobian
variable {Ω : Type} [Field Ω]

def fixing_subgroup_galois_automorphisms_alg_closure (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev alg_closure_Q := AlgebraicClosure ℚ

abbrev intermediate_field_Q_galois_automorphisms_alg_closure := IntermediateField ℚ alg_closure_Q

noncomputable abbrev field_fixing_subgroup (k : intermediate_field_Q_galois_automorphisms_alg_closure) := fixing_subgroup_galois_automorphisms_alg_closure (k : Set alg_closure_Q)

def near_identity_mod_p {p : ℕ} [Fact p.Prime] (e : alg_closure_Q →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut alg_closure_Q) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def near_identity_exists (m : ℕ) (g : RingAut alg_closure_Q) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : alg_closure_Q →+* PadicAlgCl p), m < p ∧ near_identity_mod_p e 1 g

def finitely_determined_subgroup {k : intermediate_field_Q_galois_automorphisms_alg_closure} (N : Subgroup (field_fixing_subgroup k)) : Prop :=
  ∃ S : Finset alg_closure_Q, ∀ g : field_fixing_subgroup k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

section valuation_transfer_main
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def value_group_discrete : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end valuation_transfer_main

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Filter

theorem integral_element_norm_le_one_galois_automorphisms_alg_closure {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem small_integer_norm_one (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem eventually_integral_embedding {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := integral_element_norm_le_one_galois_automorphisms_alg_closure (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, small_integer_norm_one q hd (by
    omega), one_mul] at this
  exact this

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

variable {p : ℕ} [Fact p.Prime]

instance alg_closure_is_alg_closure : IsAlgClosure ℚ alg_closure_Q := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance alg_closure_is_galois_galois_automorphisms_alg_closure : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q

noncomputable def ring_aut_to_alg_equiv_galois_automorphisms_alg_closure : RingAut alg_closure_Q →* (alg_closure_Q ≃ₐ[ℚ] alg_closure_Q) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem finite_set_stabilizing_field (S : Finset alg_closure_Q) :
    ∃ (L : intermediate_field_Q_galois_automorphisms_alg_closure) (_ : FiniteDimensional ℚ L)
    (r : RingAut alg_closure_Q →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : alg_closure_Q) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set alg_closure_Q)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp ring_aut_to_alg_equiv_galois_automorphisms_alg_closure,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set alg_closure_Q) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem finite_order_on_finite_set (S : Finset alg_closure_Q) (g : RingAut alg_closure_Q) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := finite_set_stabilizing_field S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open NumberField Module IntermediateField

noncomputable def galois_group_to_automorphism_embedding (k : intermediate_field_Q_galois_automorphisms_alg_closure) :
    field_fixing_subgroup k →* (alg_closure_Q ≃ₐ[ℚ] alg_closure_Q) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem galois_group_embedding_injective (k : intermediate_field_Q_galois_automorphisms_alg_closure) :
    Function.Injective (galois_group_to_automorphism_embedding k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem galois_group_embedding_range (k : intermediate_field_Q_galois_automorphisms_alg_closure) :
    (galois_group_to_automorphism_embedding k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixed_field_fixing_subgroup_galois_correspondence {k : intermediate_field_Q_galois_automorphisms_alg_closure} [NumberField k]
    {N : Subgroup (field_fixing_subgroup k)} (hN : finitely_determined_subgroup N) :
    (fixedField (N.map (galois_group_to_automorphism_embedding k))).fixingSubgroup = N.map
      (galois_group_to_automorphism_embedding k) := by
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set alg_closure_Q)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set alg_closure_Q)).fixingSubgroup ≤ N.map (galois_group_to_automorphism_embedding k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (galois_group_to_automorphism_embedding k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

def bounded_galois_orbit_norm_property : Prop :=
  ∀ (k : intermediate_field_Q_galois_automorphisms_alg_closure) [NumberField k] (p : ℕ) [Fact p.Prime] (e : alg_closure_Q →+* PadicAlgCl p)
    (z : alg_closure_Q),
    (∀ g : field_fixing_subgroup k, near_identity_mod_p e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open NumberField Module IntermediateField

theorem normal_closure_degree_bound_galois_automorphisms_alg_closure (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k alg_closure_Q) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] alg_closure_Q),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : intermediate_field_Q_galois_automorphisms_alg_closure) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] alg_closure_Q)), f.fieldRange : intermediate_field_Q_galois_automorphisms_alg_closure) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k alg_closure_Q = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] alg_closure_Q)),
    f.fieldRange by
    simp [normalClosure_def]]

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

namespace multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure

open Filter

theorem galois_invariant_element_in_base_field (k : intermediate_field_Q_galois_automorphisms_alg_closure) {z : alg_closure_Q} (h : ∀ g : field_fixing_subgroup k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ alg_closure_Q := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ alg_closure_Q := IsAlgClosure.isGalois ℚ alg_closure_Q
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure
