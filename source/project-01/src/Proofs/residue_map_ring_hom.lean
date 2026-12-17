import Proofs.good_valuation_family
set_option autoImplicit false

namespace transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
open transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent hiding good_ring unit_congruence_pair GoodValuationFamily exists_reduction_family universal_predicate reduction_preserves_module_structure reduction_preserves_trace_and_derivatives reduction_preserves_schemes_foundations good_basis_data derivation_structure_standard_etale_charts universal_property_holds_for_all_ab finite_dominating_set reduction_valuation_descent fg_intersection_closed valuation_bound_on_basis reduction_main_inequality main_theorem_implication_chain_foundations corollary_implication_foundations
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter
noncomputable section
variable {K K' ι : Type} [Field K] [Field K'] {W : ValuationSubring K} {W' : ValuationSubring K'} {a b : K}

def ρ (W : ValuationSubring K) : W →+* lattice_structure W := IsLocalRing.residue W
theorem residue_map_applies_to_element (h : a ∈ W) : real_span_lie W a = ρ W ⟨a, h⟩ := dif_pos h
theorem indicator_outside_set_is_zero (h : a ∉ W) : real_span_lie W a = 0 := dif_neg h
theorem indicator_of_zero_is_zero : real_span_lie W 0 = 0 := (residue_map_applies_to_element (zero_mem W)).trans (map_zero (ρ W))
theorem norm_one_residue_norm_map : real_span_lie W 1 = 1 := (residue_map_applies_to_element (one_mem W)).trans (map_one (ρ W))
theorem indicator_additive_on_set (ha : a ∈ W) (hb : b ∈ W) : real_span_lie W (a + b) = real_span_lie W a + real_span_lie W b := by
  rw [residue_map_applies_to_element ha, residue_map_applies_to_element hb, residue_map_applies_to_element (add_mem ha hb), ← map_add]; rfl
theorem indicator_subtractive_on_set (ha : a ∈ W) (hb : b ∈ W) : real_span_lie W (a - b) = real_span_lie W a - real_span_lie W b := by
  rw [residue_map_applies_to_element ha, residue_map_applies_to_element hb, residue_map_applies_to_element (sub_mem ha hb), ← map_sub]; rfl
theorem indicator_multiplicative_on_set (ha : a ∈ W) (hb : b ∈ W) : real_span_lie W (a * b) = real_span_lie W a * real_span_lie W b := by
  rw [residue_map_applies_to_element ha, residue_map_applies_to_element hb, residue_map_applies_to_element (mul_mem ha hb), ← map_mul]; rfl
theorem reduction_map_pow (ha : a ∈ W) (n : ℕ) : real_span_lie W (a ^ n) = real_span_lie W a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, norm_one_residue_norm_map]
  | succ n ih => rw [pow_succ, pow_succ, indicator_multiplicative_on_set (pow_mem ha n) ha, ih]
theorem reduction_map_natCast (n : ℕ) : real_span_lie W n = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, indicator_of_zero_is_zero]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, indicator_additive_on_set (natCast_mem W n) (one_mem W), ih, norm_one_residue_norm_map]
theorem norm_sum_x (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : real_span_lie W (∑ i ∈ s, f i) = ∑ i ∈ s, real_span_lie W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact indicator_of_zero_is_zero
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.sum_cons, Finset.sum_cons, indicator_additive_on_set (h i (Finset.mem_cons_self _ _)) (sum_mem k), ih k]
theorem residue_map_finset_prod (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ W) : real_span_lie W (∏ i ∈ s, f i) = ∏ i ∈ s, real_span_lie W (f i) := by
  induction s using Finset.cons_induction with
  | empty => exact norm_one_residue_norm_map
  | cons i s n ih =>
    have k := fun j m => h j (Finset.mem_cons_of_mem m)
    rw [Finset.prod_cons, Finset.prod_cons, indicator_multiplicative_on_set (h i (Finset.mem_cons_self _ _)) (prod_mem k), ih k]
theorem residue_map_surjective_residue_ring_homomorphism (x : lattice_structure W) : ∃ a ∈ W, real_span_lie W a = x :=
  let ⟨y, e⟩ := IsLocalRing.residue_surjective (R := W) x; ⟨y, y.2, (residue_map_applies_to_element y.2).trans e⟩
theorem reduction_map_eq_zero_iff (h : a ∈ W) : real_span_lie W a = 0 ↔ W.valuation a < 1 := by
  rw [residue_map_applies_to_element h]; exact (IsLocalRing.residue_eq_zero_iff _).trans (W.valuation_lt_one_iff ⟨a, h⟩)
theorem reduction_nonzero_implies_mem (h : real_span_lie W a ≠ 0) : a ∈ W := by_contra fun n => h (indicator_outside_set_is_zero n)
theorem reduction_nonzero_valuation_eq_one (h : real_span_lie W a ≠ 0) : W.valuation a = 1 :=
  ((W.valuation_le_one_iff a).2 (reduction_nonzero_implies_mem h)).eq_of_not_lt (mt (reduction_map_eq_zero_iff (reduction_nonzero_implies_mem h)).2 h)
theorem reduction_nonzero_implies_ne_zero (h : real_span_lie W a ≠ 0) : a ≠ 0 := fun z => h (z ▸ indicator_of_zero_is_zero)
theorem reduction_nonzero_inv_mem (h : real_span_lie W a ≠ 0) : a⁻¹ ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_inv₀, reduction_nonzero_valuation_eq_one h, inv_one])
theorem mem_and_inv_mem_implies_reduction_nonzero (z : a ≠ 0) (h : a ∈ W) (i : a⁻¹ ∈ W) : real_span_lie W a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := real_span_lie W a⁻¹) (by rw [← indicator_multiplicative_on_set h i, mul_inv_cancel₀ z, norm_one_residue_norm_map])
theorem residue_map_inv (h : real_span_lie W a ≠ 0) : real_span_lie W a⁻¹ = (real_span_lie W a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← indicator_multiplicative_on_set (reduction_nonzero_implies_mem h) (reduction_nonzero_inv_mem h), mul_inv_cancel₀ (reduction_nonzero_implies_ne_zero h), norm_one_residue_norm_map])
theorem reduction_map_det [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (h : ∀ i j, M i j ∈ W) : real_span_lie W M.det = (M.map (real_span_lie W)).det := by
  let M' : Matrix ι ι W := Matrix.of fun i j => ⟨_, h i j⟩
  have e : M.det = (M'.det : K) := (W.subtype.map_det M').symm
  rw [e, residue_map_applies_to_element M'.det.2]
  exact ((ρ W).map_det M').trans (congrArg Matrix.det (Matrix.ext fun i j => (residue_map_applies_to_element (h i j)).symm))
theorem reduction_map_lift_addMonoidHom (T : K →+ K') (h : ∀ a ∈ W, T a ∈ W') (z : ∀ a ∈ W, real_span_lie W a = 0 → real_span_lie W' (T a) = 0) :
    ∃ T' : lattice_structure W →+ lattice_structure W', ∀ a ∈ W, T' (real_span_lie W a) = real_span_lie W' (T a) := by
  choose s s1 s2 using residue_map_surjective_residue_ring_homomorphism (W := W)
  have k : ∀ a ∈ W, real_span_lie W' (T (s (real_span_lie W a))) = real_span_lie W' (T a) := fun a m => by
    rw [← sub_eq_zero, ← indicator_subtractive_on_set (h _ (s1 _)) (h a m), ← map_sub]
    exact z _ (sub_mem (s1 _) m) (by rw [indicator_subtractive_on_set (s1 _) m, s2, sub_self])
  refine ⟨AddMonoidHom.mk' (fun x => real_span_lie W' (T (s x))) fun x y => ?_, k⟩
  have := k _ (add_mem (s1 x) (s1 y))
  rwa [indicator_additive_on_set (s1 x) (s1 y), s2, s2, map_add, indicator_additive_on_set (h _ (s1 x)) (h _ (s1 y))] at this
theorem reduction_map_lift_ringHom (α : K →+* K') (h : W'.comap α = W) : ∃ β, compatible_ring_hom_pair W W' α β := by
  have m : ∀ a, α a ∈ W' ↔ a ∈ W := fun a => SetLike.ext_iff.1 h a
  obtain ⟨T, k⟩ := reduction_map_lift_addMonoidHom (W := W) (W' := W') α.toAddMonoidHom (fun a => (m a).2) fun a ha z => by_contra fun n =>
    mem_and_inv_mem_implies_reduction_nonzero (fun y => reduction_nonzero_implies_ne_zero n (by rw [y]; exact map_zero α)) ha ((m _).1 (by rw [map_inv₀]; exact reduction_nonzero_inv_mem n)) z
  replace k : ∀ a ∈ W, T (real_span_lie W a) = real_span_lie W' (α a) := k
  have nat_index_eq : T 1 = 1 := by rw [← norm_one_residue_norm_map, k _ (one_mem W), map_one, norm_one_residue_norm_map]
  have pair_two_eq_add : ∀ x y, T (x * y) = T x * T y := fun x y => by
    obtain ⟨x, hx, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
    obtain ⟨y, hy, rfl⟩ := residue_map_surjective_residue_ring_homomorphism y
    rw [← indicator_multiplicative_on_set hx hy, k _ (mul_mem hx hy), k _ hx, k _ hy, map_mul, indicator_multiplicative_on_set ((m _).2 hx) ((m _).2 hy)]
  refine ⟨⟨⟨⟨T, nat_index_eq⟩, pair_two_eq_add⟩, map_zero T, map_add T⟩, h, fun a => ?_⟩
  by_cases ha : a ∈ W
  · exact k a ha
  · rw [indicator_outside_set_is_zero ha, indicator_outside_set_is_zero (mt (m a).1 ha), map_zero]

section
variable [Algebra K K'] [o : CompatibleResidueMapClass W W'] {g : K'}
theorem reduction_map_compat_algebraMap (a : K) : algebraMap (lattice_structure W) (lattice_structure W') (real_span_lie W a) = real_span_lie W' (algebraMap K K' a) := o.monotone_in_exponent_height_place_bounds_3.2 a
theorem mem_iff_algebraMap_mem : algebraMap K K' a ∈ W' ↔ a ∈ W := SetLike.ext_iff.1 o.monotone_in_exponent_height_place_bounds_3.1 a
theorem smul_mem' (h : a ∈ W) (k : g ∈ W') : a • g ∈ W' := by rw [Algebra.smul_def]; exact mul_mem (mem_iff_algebraMap_mem.2 h) k
theorem reduction_map_smul_compat (h : a ∈ W) (k : g ∈ W') : real_span_lie W' (a • g) = real_span_lie W a • real_span_lie W' g := by
  rw [Algebra.smul_def, Algebra.smul_def, reduction_map_compat_algebraMap, indicator_multiplicative_on_set (mem_iff_algebraMap_mem.2 h) k]
theorem map_mem_colon {U : Submodule K K'} (h : g ∈ U) : real_span_lie W' g ∈ d_minus W W' U := Submodule.subset_span ⟨g, h, rfl⟩
theorem colon_mono_residue_map_module_structure {U U' : Submodule K K'} (h : U ≤ U') : d_minus W W' U ≤ d_minus W W' U' := Submodule.span_mono (Set.image_mono h)
theorem colon_top_eq_top : d_minus W W' ⊤ = ⊤ := top_unique fun x _ => let ⟨_, _, e⟩ := residue_map_surjective_residue_ring_homomorphism x; e ▸ map_mem_colon trivial
variable (g : ι → K') (li : LinearIndependent (lattice_structure W) (real_span_lie W' ∘ g)) (s : Finset ι) (c : ι → K)
include li
theorem gen_mem_W_prime (i : ι) : g i ∈ W' := reduction_nonzero_implies_mem (li.ne_zero i)
theorem map_sum_smul_eq_sum_smul_map (h : ∀ i ∈ s, c i ∈ W) : real_span_lie W' (∑ i ∈ s, c i • g i) = ∑ i ∈ s, real_span_lie W (c i) • real_span_lie W' (g i) := by
  rw [norm_sum_x _ _ fun i m => smul_mem' (h i m) (gen_mem_W_prime g li i)]
  exact Finset.sum_congr rfl fun i m => reduction_map_smul_compat (h i m) (gen_mem_W_prime g li i)
theorem exists_factor_nonzero_map : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧
    ∑ i ∈ s, c i • g i = algebraMap K K' q * ∑ i ∈ s, c' i • g i ∧ (q = 0 ∨ real_span_lie W' (∑ i ∈ s, c' i • g i) ≠ 0) := by
  suffices H : ∃ (q : K) (c' : ι → K), (∀ i ∈ s, c' i ∈ W ∧ c i = q * c' i) ∧ (q = 0 ∨ real_span_lie W' (∑ i ∈ s, c' i • g i) ≠ 0) by
    obtain ⟨q, c', h, k⟩ := H
    refine ⟨q, c', h, ?_, k⟩
    rw [← Algebra.smul_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i m => by rw [(h i m).2, mul_smul]
  by_cases h : ∀ i ∈ s, c i = 0
  · exact ⟨0, 0, fun i m => ⟨zero_mem W, by rw [h i m, zero_mul]⟩, .inl rfl⟩
  obtain ⟨i₀, h⟩ := not_forall.1 h
  obtain ⟨m₀, h⟩ := Classical.not_imp.1 h
  obtain ⟨j, m, k⟩ := s.exists_max_image (fun i => W.valuation (c i)) ⟨i₀, m₀⟩
  have z : c j ≠ 0 := fun z => h (by simpa [z] using k i₀ m₀)
  have l : ∀ i ∈ s, c i / c j ∈ W := fun i x => (W.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (k i x) zero_le)
  refine ⟨c j, fun i => c i / c j, fun i x => ⟨l i x, (mul_div_cancel₀ _ z).symm⟩, .inr fun e => ?_⟩
  rw [map_sum_smul_eq_sum_smul_map g li s _ l] at e
  have := linearIndependent_iff'.1 li s (fun i => real_span_lie W (c i / c j)) e j m
  rw [div_self z, norm_one_residue_norm_map] at this
  exact one_ne_zero this
theorem coeff_in_W_of_sum_mem (h : ∑ i ∈ s, c i • g i ∈ W') : ∀ i ∈ s, c i ∈ W := fun i m => by
  obtain ⟨q, c', k, e, u⟩ := exists_factor_nonzero_map g li s c
  rw [(k i m).2]
  refine mul_mem ?_ (k i m).1
  rcases u with rfl | u
  · exact zero_mem W
  · have := mul_mem h (reduction_nonzero_inv_mem u)
    rw [e, mul_inv_cancel_right₀ (reduction_nonzero_implies_ne_zero u)] at this
    exact mem_iff_algebraMap_mem.1 this
end
theorem is_scalar_tower_map {K'' : Type} [Field K''] {W'' : ValuationSubring K''} [Algebra K K'] [Algebra K' K''] [Algebra K K''] [CompatibleResidueMapClass W W'] [CompatibleResidueMapClass W' W'']
    [CompatibleResidueMapClass W W''] (h : IsScalarTower K K' K'') : IsScalarTower (lattice_structure W) (lattice_structure W') (lattice_structure W'') := IsScalarTower.of_algebraMap_eq fun x => by
  obtain ⟨a, -, rfl⟩ := residue_map_surjective_residue_ring_homomorphism x
  rw [reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, reduction_map_compat_algebraMap, ← IsScalarTower.algebraMap_apply]
theorem eventually_ne_zero_valuation {𝒲 : unit_congruence_pair 𝕜} (r : GoodValuationFamily 𝒲) [Algebra 𝕜 K] [good_ring 𝕜 K] (z : a ≠ 0) : ∀ᶠ p in approximation_transfer_3, real_span_lie (𝒲 K p) a ≠ 0 :=
  ((r.mem K a).and (r.mem K a⁻¹)).mono fun _ h => mem_and_inv_mem_implies_reduction_nonzero z h.1 h.2
theorem trivial_extension_instance : good_ring 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩

end
end transcendence_bounded_freeness.char_zero_reduction_valuation.reduction_modulo_prime
