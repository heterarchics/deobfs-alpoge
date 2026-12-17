module
public import Proofs.subspace_theorem_height
public import Proofs.stalk_definedness_generic_point

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace valuation_stalk_construction
variable {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} {F : Type} [Field F] [Algebra k F]

def stalk_ring_isomorphism (x : V.X) : V.X.presheaf.stalk x ≃+* stalk_image_subring x :=
  RingEquiv.ofBijective (algebraMap (V.X.presheaf.stalk x) V.K).rangeRestrict
    ⟨fun _ _ h => stalk_to_function_field_injective_valuation_wronskian_derivation_main x (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩

def topointed_stalk_hom (P : V.pointed_stalk_hom F) : bounded_height_framework.V.pointed_stalk_hom V.K F where
  A := stalk_image_subring P.pt
  φ := P.eval.comp (stalk_ring_isomorphism P.pt).symm.toRingHom

theorem valuation_ring_membership_characterization_valuation_stalk_construction (P : V.pointed_stalk_hom F) (f : V.K) : f ∈ (topointed_stalk_hom P).A ↔ formally_rational_at_point P.pt f := Iff.rfl

private theorem valuation_homomorphism_equals_evaluation (P : V.pointed_stalk_hom F) (y : stalk_image_subring P.pt) : (topointed_stalk_hom P).φ y = P.gen_element_of_index_schanuel_main_existence y := by
  obtain ⟨_, a, rfl⟩ := y
  rw [proper_integral_group_object_etale_derivations_galois_spectrum.pointed_stalk_hom.evaluation_agrees_with_map_on_stalk]
  exact congrArg P.eval ((RingEquiv.symm_apply_eq _).2 rfl)

theorem valuation_part_equals_evaluation_map (P : V.pointed_stalk_hom F) : (topointed_stalk_hom P).val = P.gen_element_of_index_schanuel_main_existence := by
  funext y
  unfold bounded_height_framework.V.pointed_stalk_hom.val
  split_ifs with h
  · exact valuation_homomorphism_equals_evaluation P ⟨y, h⟩
  · show 0 = Function.extend (algebraMap _ V.K) P.eval 0 y
    rw [Function.extend_apply' _ _ _ h]
    rfl

private theorem eval_point_commutes_with_aeval (P : V.pointed_stalk_hom F) {σ : Type} {w : σ → V.K} (hw : ∀ j, formally_rational_at_point P.pt (w j))
    (p : MvPolynomial σ ℤ) : formally_rational_at_point P.pt (MvPolynomial.aeval w p) ∧
      P.gen_element_of_index_schanuel_main_existence (MvPolynomial.aeval w p) = MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ w) p := by
  let w₀ : σ → stalk_image_subring P.pt := fun j => ⟨w j, hw j⟩
  have key : ∀ {S : Type} [CommRing S] (ψ : stalk_image_subring P.pt →+* S),
      ψ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (ψ ∘ w₀) p := by
    intro S _ ψ
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
      RingHom.ext_int (ψ.comp _) (algebraMap ℤ S)]
  have h₁ : MvPolynomial.aeval w p = ((MvPolynomial.aeval w₀ p : stalk_image_subring P.pt) : V.K) :=
    (key (stalk_image_subring P.pt).subtype).symm
  have h₂ : (topointed_stalk_hom P).φ (MvPolynomial.aeval w₀ p) = MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ w) p :=
    (key (topointed_stalk_hom P).φ).trans (congrArg (fun u => MvPolynomial.aeval u p) (funext fun j => valuation_homomorphism_equals_evaluation P (w₀ j)))
  rw [h₁]
  exact ⟨(MvPolynomial.aeval w₀ p).2, (valuation_homomorphism_equals_evaluation P _).symm.trans h₂⟩

theorem lifted_valuation_ring_property [NumberField k] {G G' : ℕ → ℕ} (hG : Lift G G') (hL : size_bound_class.entropy_admissibility G) {q s g : ℕ}
    (𝒜 : V.covering_data_divisor_valuation_covering_data q s) (h𝒜 : 𝒜.size_bound_class g) [NumberField F] (P : V.pointed_stalk_hom F) (hP : P.pt ∈ (𝒜.U 0).1) {f : V.K}
    (hf : bounded_dependence_with_constant g 𝒜.τ f) (hreg : ¬ formally_rational_at_point P.pt f) : bounded_algebraic_dependence (G' g) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) := by
  obtain ⟨-, -, -, -, h_extra_param, -, -, -, h_valuation_norm, -⟩ := hL
  have hlt : ∀ b, b < G b := fun b => calc
    b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.1.2 b
  have hmono : ∀ {σ : Type} {e e' : ℕ} (H : MvPolynomial σ ℤ), e ≤ e' → bounded_height_number_field_structure e H → bounded_height_number_field_structure e' H :=
    fun _ he hH => ⟨hH.1.trans he, hH.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩
  let E : alg_indep_data_algebraic_independence_bounding := ⟨V.K, Fin V.dim, 𝒜.τ, 𝒜.independent⟩
  have hsg := h𝒜.1
  have hbase : Function.Injective 𝒜.base := 𝒜.independent.injective.of_comp
  have hdim : V.dim ≤ s := by simpa using Fintype.card_le_of_injective _ hbase
  have bounded_submodule_family : E.good_tuple_structure_truncated_gauge_approximation g (𝒜.t 0) := ⟨by simp only [E, Fintype.card_fin]; omega, by simp only [Fintype.card_fin]; omega,
    h𝒜.2 0⟩
  have hgen : f ∈ gen (𝒜.t 0) := by rw [𝒜.unit_ratio_nonvanishing]; trivial
  obtain ⟨a, b, -, hb, corollary_Q, hab⟩ := h_extra_param E g (Fin s) (𝒜.t 0) f bounded_submodule_family hf hgen
  have ht : ∀ j, formally_rational_at_point P.pt (𝒜.t 0 j) := fun j =>
    (𝒜.psi_eval_dense_set_cover_map 0 (𝒜.t 0 j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt hP
  have hspec : structure_equivalence_under_substitution (𝒜.t 0) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.t 0) := fun p hp => by
    rw [← (eval_point_commutes_with_aeval P ht p).2, hp, ← map_zero (algebraMap k V.K), proper_integral_group_object_etale_derivations_galois_spectrum.pointed_stalk_hom.evaluation_on_constants, map_zero]
  have complex_sign_to_zmod2 : MvPolynomial.aeval (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.t 0) b = 0 := by
    rw [← (eval_point_commutes_with_aeval P ht b).2]
    by_contra kernel_nonzero
    have hunit := (proper_integral_group_object_etale_derivations_galois_spectrum.pointed_stalk_hom.evaluation_nonzero_iff_valuation P).1 kernel_nonzero
    rw [(eq_inv_mul_iff_mul_eq₀ corollary_Q).2 hab] at hreg
    exact hreg ((stalk_image_subring P.pt).mul_mem hunit.2.2 (eval_point_commutes_with_aeval P ht a).1)
  obtain ⟨H, h_alg_indep_apply, h_second_component_16, hH⟩ := h_valuation_norm E (G g) (Fin s) (𝒜.t 0) 𝒜.base b rfl
    (fun l => let ⟨R, r_nonneg, hRb, hR⟩ := h𝒜.2 0 l; ⟨R, r_nonneg, hmono R (hlt g).le hRb, hR⟩) hb corollary_Q
  have tower_growth_result : Monotone fun n => G^[n] g :=
    monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact (hlt _).le
  have h_iso : G (G g) ≤ G' g := (tower_growth_result (by norm_num : 2 ≤ 99)).trans (hG.2 g)
  have hz : MvPolynomial.aeval ((P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.t 0) ∘ 𝒜.base) H = 0 := hH F _ hspec complex_sign_to_zmod2
  exact ⟨H, h_alg_indep_apply, hmono H h_iso h_second_component_16, hz⟩

end valuation_stalk_construction

open valuation_stalk_construction in
theorem main_result_valuation_wronskian_derivation_main_2 : valuation_stalk_construction := by
  intro G G' hG hL k _ _ V q s 𝒜 F _ _ _ P hP
  refine ⟨topointed_stalk_hom P, valuation_part_equals_evaluation_map P, fun g h𝒜 => ?_⟩
  by_cases hgen : exponent_bound_membership g 𝒜.τ (topointed_stalk_hom P)
  · exact Or.inr hgen
  · simp only [exponent_bound_membership, not_forall] at hgen
    obtain ⟨f, hf, hfA⟩ := hgen
    exact Or.inl (lifted_valuation_ring_property hG hL 𝒜 h𝒜 P hP hf hfA)

end bounded_height_framework.distance_completeness
