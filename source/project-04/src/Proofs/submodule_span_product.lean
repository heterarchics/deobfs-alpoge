import Proofs.graded_module_annihilation
import Proofs.transcendence_basis_transfer_2
import Proofs.valuation_inequality_char_zero

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.submodule_power_finite_generation
open Submodule Set Filter
open transcendence_bounded_freeness.dual_pair_separation (dual_pair_separation p_basis_structure approximation_transfer_3 residue_field_of_W reduction_mod_W CompatibleResidueMapClass map_stab compatible_ring_hom_pair existence_of_constant_main)
open transcendence_bounded_freeness.char_zero_reduction_valuation (good_ring def_bounded_approximation_arrays_2 GoodValuationFamily full_closure_structure_instance reduction_preserves_trace_and_discriminant_foundations_2)
open transcendence_bounded_freeness.char_zero_reduction_valuation.residue_ring_homomorphism (reduction_map_mem_iff_exists_preimage residue_map_finset_prod)
open transcendence_bounded_freeness.char_zero_reduction_valuation.valuation_bound_submodule (reduction_map_compat_algebraMap residue_map_surjective_residue_ring_homomorphism eventually_reduction_preserves_prod eventually_prime_reduction_valuation_finite_generation finset_prod_finitely_generated norm_one_residue_norm_map)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem m_theorem {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] (h : field_extension_finitely_generated dual_algebraic_closure_Q K) : good_ring dual_algebraic_closure_Q K :=
  { char_zero_extension dual_algebraic_closure_Q K with
    fg := h
    reg := fun a p => IntermediateField.mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem derivation_wronskian_property_transfer {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : tangent_space_structure z D) : dual_pair_separation z D :=
  ⟨h.dual, h.tb.1, h.fin, h.adjoin_separable⟩
theorem algebraic_identity_TEPQ {S : Type} [CommSemiring S] (M B K : S) (m q A j : ℕ) : (M ^ (m + 1) * B ^ (q * (m + 2))) ^ j * (M ^ (1 + A * m) * K * B ^ (q * (m + 2) * A)) =
    B ^ (q * ((m + 2) * (j + A))) * (M ^ ((m + 1) * j + (1 + A * m)) * K) := by ring
section
variable {k Ω R L I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L)
abbrev pm (F : Submodule Ω R) : Submodule Ω L := ∏ i, F.map (ι i).toLinearMap
theorem pm_preserves_submodule_product (F K : Submodule Ω R) (n : ℕ) : pm ι (F ^ n * K) = pm ι F ^ n * pm ι K := by
  simp only [pm, Submodule.map_mul, Submodule.map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
theorem pm_as_span_of_products (F : Submodule Ω R) : pm ι F = span Ω {a | ∃ f : I → R, (∀ i, f i ∈ F) ∧ a = ∏ i, ι i (f i)} := by
  have : pm ι F = ∏ i, span Ω (ι i '' F) := Finset.prod_congr rfl fun i _ => (span_eq (F.map (ι i).toLinearMap)).symm
  rw [this, Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨f, p, e⟩ => ?_, fun ⟨f, p, e⟩ => ⟨_, fun i => ⟨_, p i, rfl⟩, e.symm⟩⟩
  choose c q r using p
  exact ⟨c, q, e.symm.trans (Finset.prod_congr rfl fun i _ => (r i).symm)⟩
variable [Algebra k Ω] [Algebra k L] [IsScalarTower k Ω L]
variable (k Ω L) in
def ex : Submodule k L →* Submodule Ω L where
  toFun A := span Ω A
  map_one' := by
    show span Ω ((1 : Submodule k L) : Set L) = 1
    rw [one_eq_span (R := k), span_span_of_tower, one_eq_span]
  map_mul' A B := by
    show span Ω ((A * B : Submodule k L) : Set L) = span Ω A * span Ω B
    rw [mul_eq_span_mul_set A B, span_span_of_tower, span_mul_span]
variable (Ω) in
theorem span_commutes_with_submodule_product (M K : Submodule k L) (n : ℕ) : span Ω ((M ^ n * K : Submodule k L) : Set L) = span Ω (M : Set L) ^ n * span Ω (K : Set L) :=
  ((ex k Ω L).map_mul _ _).trans (congrArg (· * ex k Ω L K) ((ex k Ω L).map_pow _ _))
theorem combined_construction {τ : Type} (t : τ → Ω) {M 𝒦 : Submodule k L} {V K : Submodule Ω R} (hM : span Ω (M : Set L) ≤ pm ι V) (hK : span Ω (𝒦 : Set L) = pm ι K) {e n : ℕ} {g : L}
    (h : g ∈ span k (insert 1 (range (algebraMap Ω L ∘ t))) ^ e * (M ^ n * 𝒦)) : g ∈ pm ι (V ^ n * K) := by
  have a : g ∈ span Ω _ := subset_span h
  have b : span Ω (insert 1 (range (algebraMap Ω L ∘ t))) ≤ 1 := span_le.2 (by
    rintro _ (rfl | ⟨a, rfl⟩)
    exacts [Submodule.one_le.1 le_rfl, Submodule.algebraMap_mem _])
  have c := mul_le_mul' (pow_le_pow_left' b e) (mul_le_mul' (pow_le_pow_left' hM n) hK.le)
  rw [one_pow, one_mul, ← pm_preserves_submodule_product] at c
  refine c ?_
  have d := (span_commutes_with_submodule_product Ω _ _ e).le a
  rwa [span_span_of_tower, span_commutes_with_submodule_product] at d
variable {A : ValuationSubring k} {B : ValuationSubring Ω} {S : ValuationSubring R} {T : ValuationSubring L}
variable (A B T) in
theorem predicate_closed_under_iterate [CompatibleResidueMapClass A B] [CompatibleResidueMapClass B T] [CompatibleResidueMapClass A T] : IsScalarTower (residue_field_of_W A) (residue_field_of_W B) (residue_field_of_W T) := .of_algebraMap_eq fun c => by
  obtain ⟨c, rfl⟩ := residue_map_surjective_residue_ring_homomorphism _ c
  rw [reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, ← IsScalarTower.algebraMap_apply]
theorem base_change_map_commute [CompatibleResidueMapClass B S] [CompatibleResidueMapClass B T] {j : R →ₐ[Ω] L} {j' : residue_field_of_W S →ₐ[residue_field_of_W B] residue_field_of_W T} (h : ∀ g, j' (reduction_mod_W _ g) = reduction_mod_W _ (j g)) (E : Submodule Ω R) :
    (map_stab B S E).map j'.toLinearMap = map_stab B T (E.map j.toLinearMap) := by
  rw [map_stab, map_stab, Submodule.map_span, Submodule.map_coe, image_image, image_image]
  exact congrArg _ (image_congr fun g _ => h g)
end
section
variable {Ω R L τ κ I : Type} [Field Ω] [Field R] [Field L] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [Algebra Ω L] [Algebra dual_algebraic_closure_Q L] [Fintype τ] [Fintype κ] [Fintype I]
  [DecidableEq τ] [DecidableEq κ] {W : def_bounded_approximation_arrays_2 dual_algebraic_closure_Q} {ι : I → R →ₐ[Ω] L}
theorem span_product_eq_pm_prime {p : ℕ} [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W L p)] {ι' : I → residue_field_of_W (W R p) →ₐ[residue_field_of_W (W Ω p)] residue_field_of_W (W L p)} (h : ∀ i g, ι' i (reduction_mod_W _ g) = reduction_mod_W _ (ι i g))
    (h' : ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p) {V : Submodule Ω R} {F : Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p))} (l : F ≤ map_stab _ _ V) :
    span (residue_field_of_W (W Ω p)) {a | ∃ g : I → R, (∀ i, g i ∈ submodule_filter_set W V p F) ∧ a = reduction_mod_W (W L p) (∏ i, ι i (g i))} = pm ι' F := by
  rw [pm_as_span_of_products]
  congr 1
  ext a
  refine ⟨fun ⟨g, q, e⟩ => ⟨fun i => reduction_mod_W _ (g i), fun i => (q i).2.2, ?_⟩, fun ⟨f, q, e⟩ => ?_⟩
  · rw [e, residue_map_finset_prod _ fun i => h' i _ (q i).2.1]
    exact Finset.prod_congr rfl fun i _ => (h i _).symm
  · choose g a1 a2 a3 using fun i => reduction_map_mem_iff_exists_preimage.1 (l (q i))
    refine ⟨g, fun i => ⟨a1 i, a2 i, show reduction_mod_W _ (g i) ∈ F by rw [a3]; exact q i⟩, ?_⟩
    rw [e, residue_map_finset_prod _ fun i => h' i _ (a2 i)]
    exact Finset.prod_congr rfl fun i _ => by rw [← h, a3]
variable [IsScalarTower dual_algebraic_closure_Q Ω R] [IsScalarTower dual_algebraic_closure_Q Ω L] [good_ring dual_algebraic_closure_Q Ω] [good_ring dual_algebraic_closure_Q R] [good_ring dual_algebraic_closure_Q L]
variable (Ω R L) in
theorem eventually_nonempty_algebra_instances (hW : GoodValuationFamily W) : ∀ᶠ p in approximation_transfer_3, Nonempty (CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W Ω p)) ∧ Nonempty (CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W R p)) ∧ Nonempty (CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)) ∧
    Nonempty (CompatibleResidueMapClass (W Ω p) (W R p)) ∧ Nonempty (CompatibleResidueMapClass (W Ω p) (W L p)) := by
  filter_upwards [(full_closure_structure_instance W hW dual_algebraic_closure_Q Ω).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q R).1, (full_closure_structure_instance W hW dual_algebraic_closure_Q L).1, (full_closure_structure_instance W hW Ω R).1, (full_closure_structure_instance W hW Ω L).1] with p a b c d e using ⟨a.1, b.1, c.1, d.1, e.1⟩
variable (ι) in
theorem hom (hW : GoodValuationFamily W) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W L p)], ∃ ι' : I → residue_field_of_W (W R p) →ₐ[residue_field_of_W (W Ω p)] residue_field_of_W (W L p),
    (∀ i g, ι' i (reduction_mod_W _ g) = reduction_mod_W _ (ι i g)) ∧ ∀ i, ∀ g ∈ W R p, ι i g ∈ W L p := by
  have hι : ∀ i, ∀ᶠ p in approximation_transfer_3, ∃ β, compatible_ring_hom_pair (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower dual_algebraic_closure_Q R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars dual_algebraic_closure_Q).commutes c).symm
    exact (full_closure_structure_instance W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.monomial_X_mul_ball_containment⟩
  filter_upwards [eventually_all.2 hι] with p hβ _ _
  choose β hβ using hβ
  exact ⟨fun i => ⟨β i, fun c => by
    obtain ⟨c, rfl⟩ := residue_map_surjective_residue_ring_homomorphism _ c
    rw [reduction_map_compat_algebraMap, reduction_map_compat_algebraMap]
    exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2, fun i g m => ValuationSubring.mem_comap.1 ((hβ i).1.ge m)⟩
theorem eventually_reduction_commutes_with_power (hW : GoodValuationFamily W) {U : Submodule dual_algebraic_closure_Q L} (f : U.FG) (j : ℕ) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)], map_stab (W dual_algebraic_closure_Q p) (W L p) (U ^ j) = map_stab _ _ U ^ j := by
  filter_upwards [eventually_reduction_preserves_prod full_closure_structure_instance hW (Finset.range j) fun _ => f] with p a _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range] at this
variable (Ω) in
theorem eventually_reduction_commutes_with_span (hW : GoodValuationFamily W) {U : Submodule dual_algebraic_closure_Q L} (f : U.FG) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W Ω p)] [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W L p)],
    span (residue_field_of_W (W Ω p)) (map_stab (W dual_algebraic_closure_Q p) (W L p) U : Set (residue_field_of_W (W L p))) = map_stab _ _ (span Ω (U : Set L)) := by
  obtain ⟨s, rfl⟩ := f
  filter_upwards [(full_closure_structure_instance W hW dual_algebraic_closure_Q L).2.2.1 s s.finite_toSet, (full_closure_structure_instance W hW Ω L).2.2.1 s s.finite_toSet] with p a b _ _ _
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
  rw [a.1, span_span_of_tower, span_span_of_tower, b.1]
variable (ι) in
theorem eventually_pm_commutes_with_reduction (hW : GoodValuationFamily W) {V : Submodule Ω R} (f : V.FG) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W L p)] (ι' : I → residue_field_of_W (W R p) →ₐ[residue_field_of_W (W Ω p)] residue_field_of_W (W L p)),
    (∀ i g, ι' i (reduction_mod_W _ g) = reduction_mod_W _ (ι i g)) → map_stab (W Ω p) (W L p) (pm ι V) = pm ι' (map_stab _ _ V) := by
  filter_upwards [eventually_reduction_preserves_prod full_closure_structure_instance hW Finset.univ fun i => f.map (ι i).toLinearMap] with p a _ _ ι' h
  exact Eq.trans a (Finset.prod_congr rfl fun i _ => (base_change_map_commute (h i) V).symm)
theorem eval_shift_hom [DecidableEq I] (product_submodule_span_main : product_submodule_span_condition) (hW : GoodValuationFamily W) {t : τ → Ω} {y : κ → R} {D₀ D₁ D₂} (f₀ : tangent_space_structure (k := dual_algebraic_closure_Q) t D₀) (f₁ : tangent_space_structure (k := dual_algebraic_closure_Q) (Sum.elim (algebraMap Ω R ∘ t) y) D₁)
    (f₂ : tangent_space_structure (k := dual_algebraic_closure_Q) (Z t y ι) D₂) : ∀ᶠ p in approximation_transfer_3, ∀ [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W Ω p)] [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W R p)] [CompatibleResidueMapClass (W dual_algebraic_closure_Q p) (W L p)] [CompatibleResidueMapClass (W Ω p) (W R p)] [CompatibleResidueMapClass (W Ω p) (W L p)],
    (∃ C, p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C) ∧ (∃ C', p_basis_structure p (reduction_mod_W (W L p) ∘ Z t y ι) C') ∧ ∀ (ι' : I → residue_field_of_W (W R p) →ₐ[residue_field_of_W (W Ω p)] residue_field_of_W (W L p)),
      (∀ i g, ι' i (reduction_mod_W _ g) = reduction_mod_W _ (ι i g)) → ∀ C C', p_basis_structure p (reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C → p_basis_structure p (reduction_mod_W (W L p) ∘ Z t y ι) C' →
        ∀ Θ F : Submodule (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)), (∀ g ∈ Θ, C g ∈ F) → (∀ g ∈ pm ι' Θ, C' g ∈ pm ι' F) ∧ ∀ G : Submodule (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W L p)),
          is_leading_term_filtered_submodule_leading_term_transcendence p (reduction_mod_W _ ∘ y) C Θ F → span (residue_field_of_W (W Ω p)) (G : Set (residue_field_of_W (W L p))) = pm ι' Θ → span (residue_field_of_W (W Ω p)) (C' '' (span (residue_field_of_W (W dual_algebraic_closure_Q p))
            (insert 1 (range (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W L p)) ∘ reduction_mod_W _ ∘ t))) ^ (Fintype.card τ * (p - 1)) * G :)) = pm ι' F := by
  filter_upwards [(reduction_preserves_trace_and_discriminant_foundations_2 W hW Ω Ω).2 _ _ D₀ (derivation_wronskian_property_transfer f₀), (reduction_preserves_trace_and_discriminant_foundations_2 W hW R R).2 _ _ D₁ (derivation_wronskian_property_transfer f₁), (reduction_preserves_trace_and_discriminant_foundations_2 W hW L L).2 _ _ D₂ (derivation_wronskian_property_transfer f₂), (full_closure_structure_instance W hW dual_algebraic_closure_Q L).1, eventually_prime_reduction_valuation_finite_generation] with p a b c o pp _ _ _ _ _
  obtain ⟨-, _, _⟩ := o
  obtain ⟨E₀, g₀, -⟩ := a
  obtain ⟨E₁, g₁, -⟩ := b
  obtain ⟨E₂, g₂, -⟩ := c
  refine ⟨existence_of_constant_main p (residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ E₁ pp g₁, existence_of_constant_main p (residue_field_of_W (W dual_algebraic_closure_Q p)) _ _ _ E₂ pp g₂, fun ι' h C C' hC hC' Θ F cl => ?_⟩
  have e1 : reduction_mod_W (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y = Sum.elim (algebraMap (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) ∘ reduction_mod_W _ ∘ t) (reduction_mod_W _ ∘ y) := funext fun i => by
    rcases i with i | i
    exacts [(reduction_map_compat_algebraMap _ _).symm, rfl]
  have e2 : reduction_mod_W (W L p) ∘ Z t y ι = Z (reduction_mod_W _ ∘ t) (reduction_mod_W _ ∘ y) ι' := funext fun i => by
    rcases i with i | i
    exacts [(reduction_map_compat_algebraMap _ _).symm, (h _ _).symm]
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W R p)
  have := predicate_closed_under_iterate (W dual_algebraic_closure_Q p) (W Ω p) (W L p)
  rw [e1] at g₁ hC
  rw [e2] at hC'
  exact product_submodule_span_main p (residue_field_of_W (W dual_algebraic_closure_Q p)) (residue_field_of_W (W Ω p)) (residue_field_of_W (W R p)) τ κ (reduction_mod_W _ ∘ t) (reduction_mod_W _ ∘ y) E₀ E₁ C pp g₀ g₁ hC Θ F cl (residue_field_of_W (W L p)) I ι' C' hC'
end
end derivation_approximation_framework.submodule_power_finite_generation
