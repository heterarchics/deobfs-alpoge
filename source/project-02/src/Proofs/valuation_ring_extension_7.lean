import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace valuation_ring_extension

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem alg_closed_algebraic_is_scalar [IsAlgClosed k] {g : F}
    (h : IsAlgebraic k g) : ∃ c : k, g = algebraMap k F c := by
  have hi := h.isIntegral
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff (A := k) (x := g)).mp
    (Polynomial.natDegree_eq_of_degree_eq_some hd)
  exact ⟨c, hc.symm⟩

private theorem coord_ratios_algebraic [alg_closed_char_zero_with_transcendental_ext k F] {g : F} (hg : Transcendental k g) :
    Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun _ : Unit => g)) F := by
  obtain ⟨x, -, hfin⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).finite_type_integral_finitely_generated
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin k ({x} : Set F)) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  have h2 : Algebra.trdeg k F ≤ Cardinal.mk ({x} : Set F) :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk k ({x} : Set F)
  have hind : AlgebraicIndependent k (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hg
  refine (hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_).isAlgebraic
  simpa using h2

private theorem valuation_vanishes_on_nonzero_polys [alg_closed_char_zero_with_transcendental_ext k F] [IsAlgClosed k] (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (P : valuation_subring_data_reduced_basis_valuation k F) {g : F}
    (hg : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.to_fin_conversion (g - algebraMap k F c) = 0) :
    ∀ (n : ℕ) (q : Polynomial k), q.natDegree = n → q ≠ 0 →
      Polynomial.aeval g q ≠ 0 ∧ P.to_fin_conversion (Polynomial.aeval g q) = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hn hq
    have hc : q.coeff 0 ≠ 0 := by
      intro h0
      apply hq
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn, h0, map_zero]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.aeval_C]
    exact ⟨(map_ne_zero _).mpr hc, hC k F P _ hc⟩
  | succ n ih =>
    intro q hn hq
    have total_degree_nonneg : q.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (by omega : q.natDegree ≠ 0)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q total_degree_nonneg
    have gauss_valuation_on_polynomials := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hc
    have hq' : q /ₘ (Polynomial.X - Polynomial.C c) ≠ 0 := by
      intro h
      rw [h, mul_zero] at gauss_valuation_on_polynomials
      exact hq gauss_valuation_on_polynomials.symm
    have total_coeff_degree : (q /ₘ (Polynomial.X - Polynomial.C c)).natDegree = n := by
      have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hq'
      rw [gauss_valuation_on_polynomials, Polynomial.natDegree_X_sub_C] at this
      omega
    obtain ⟨h1, h2⟩ := ih _ total_coeff_degree hq'
    rw [← gauss_valuation_on_polynomials, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    refine ⟨mul_ne_zero (hg c).1 h1, ?_⟩
    rw [hM k F P _ _ (hg c).1 h1, (hg c).2, h2, add_zero]

private theorem frobenius_root_in_base_field [alg_closed_char_zero_with_transcendental_ext k F] (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {g : F} (hg : P.upper_tail_sup 0 g) :
    ∃ c : k, P.upper_tail_sup 1 (g - algebraMap k F c) := by
  have : IsAlgClosed k := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).h_alg_closed
  by_cases halg : IsAlgebraic k g
  · obtain ⟨c, rfl⟩ := alg_closed_algebraic_is_scalar halg
    exact ⟨c, Or.inl (sub_self _)⟩
  by_contra hno
  push Not at hno
  have alg_elem_in_bot_over_alg_closed : ∀ c : k, g - algebraMap k F c ≠ 0 ∧ P.to_fin_conversion (g - algebraMap k F c) = 0 := by
    intro c
    have h1 := hno c
    have kernel_nonzero : g - algebraMap k F c ≠ 0 := fun h => h1 (Or.inl h)
    have h0 : P.upper_tail_sup 0 (g - algebraMap k F c) := P.val_sub_valuation_algebraic_properties_3 hM hA hg (P.zero_algebraMap hC c)
    have h2 := (P.iff_le_valuation kernel_nonzero).mp h0
    have h3 : ¬ 1 ≤ P.to_fin_conversion (g - algebraMap k F c) := fun h => h1 (Or.inr h)
    exact ⟨kernel_nonzero, by omega⟩
  have := coord_ratios_algebraic (k := k) (F := F) (g := g) halg
  obtain ⟨p, hp0, hpz⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin k (Set.range fun _ : Unit => g)) P.frame_K_of_other_place
  have h_deg : ∀ a : Algebra.adjoin k (Set.range fun _ : Unit => g), a ≠ 0 →
      algebraMap _ F a ≠ 0 ∧ P.to_fin_conversion (algebraMap _ F a) = 0 := by
    intro a ha
    have hmem : (a : F) ∈ Algebra.adjoin k ({g} : Set F) := by
      simpa [Set.range_const] using a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨q, hq⟩ := hmem
    have zero_character_bounded_denominator : q ≠ 0 := by
      rintro rfl
      apply ha
      ext
      simpa using hq.symm
    change (a : F) ≠ 0 ∧ P.to_fin_conversion (a : F) = 0
    rw [← hq]
    exact valuation_vanishes_on_nonzero_polys hM hC P alg_elem_in_bot_over_alg_closed _ q rfl zero_character_bounded_denominator
  have hz := P.valuation_uniformizer_val hP
  have norm_nonneg_z := P.valuation_uniformizer_is_nonzero hP
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hpz
  have hj : p.natTrailingDegree ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp0
  rw [← Finset.add_sum_erase _ _ hj] at hpz
  have h_prod_bound : P.upper_tail_sup (p.natTrailingDegree + 1) (∑ i ∈ p.support.erase p.natTrailingDegree,
      algebraMap _ F (p.coeff i) * P.frame_K_of_other_place ^ i) := by
    apply P.valuation_sum_of_each_ge hA
    intro i hi
    have hij : p.natTrailingDegree < i :=
      lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp i (Finset.mem_of_mem_erase hi))
        (Ne.symm (Finset.ne_of_mem_erase hi))
    have hci := h_deg (p.coeff i) (Polynomial.mem_support_iff.mp (Finset.mem_of_mem_erase hi))
    right
    rw [hM k F P _ _ hci.1 (pow_ne_zero _ norm_nonneg_z), hci.2, P.valuation_nat_pow_scales hM norm_nonneg_z, hz]
    omega
  have hcj := h_deg (p.coeff p.natTrailingDegree) (Polynomial.mem_support_iff.mp hj)
  have hlead := eq_neg_of_add_eq_zero_left hpz
  have hneg := P.val_neg_valuation_algebraic_properties_3 hM h_prod_bound
  rw [← hlead] at hneg
  rcases hneg with h | h
  · exact mul_ne_zero hcj.1 (pow_ne_zero _ norm_nonneg_z) h
  · rw [hM k F P _ _ hcj.1 (pow_ne_zero _ norm_nonneg_z), hcj.2, P.valuation_nat_pow_scales hM norm_nonneg_z, hz] at h
    omega

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k k'] [Algebra k F'] [Algebra k' F']
  [Algebra F F'] [IsScalarTower k k' F'] [IsScalarTower k F F']

private theorem linear_independent_preserved (hE : linearly_disjoint_extension k F k' F') {ι : Type} (b : Module.Basis ι k k') :
    LinearIndependent F (fun i => algebraMap k' F' (b i)) := by
  rw [linearIndependent_iff]
  intro l hl
  apply TensorProduct.sum_tmul_basis_left_eq_zero b l
  apply hE.2
  rw [map_zero]
  rw [Finsupp.linearCombination_apply] at hl
  simpa [Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm] using hl

private theorem adjoin_element_is_finite_combination {ι : Type} (b : Module.Basis ι k k') {r : F'}
    (hr : r ∈ Algebra.adjoin k' (Set.range (algebraMap F F'))) :
    ∃ φ : ι →₀ F, r = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ := by
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    (IsScalarTower.toAlgHom k F F')
  have hrange : r ∈ Set.range f := by
    refine Algebra.adjoin_induction (p := fun x _ => x ∈ Set.range f) ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨a, rfl⟩
      exact ⟨1 ⊗ₜ a, by simp [f]⟩
    · intro c
      exact ⟨c ⊗ₜ 1, by simp [f]⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, map_add f u v⟩
    · rintro x y - - ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u * v, map_mul f u v⟩
  obtain ⟨x, rfl⟩ := hrange
  obtain ⟨φ, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨φ, ?_⟩
  rw [Finsupp.linearCombination_apply]
  simp [f, Finsupp.sum, map_sum, Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def,
    mul_comm]

private theorem fraction_ring_element_as_quotient (hE : linearly_disjoint_extension k F k' F') {ι : Type} (b : Module.Basis ι k k') (y : F') :
    ∃ φ ψ : ι →₀ F, y = Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ /
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
  have hy : y ∈ IntermediateField.adjoin k' (Set.range (algebraMap F F')) := by
    rw [hE.1]; exact IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  obtain ⟨φ, rfl⟩ := adjoin_element_is_finite_combination b hr
  obtain ⟨ψ, rfl⟩ := adjoin_element_is_finite_combination b hs
  exact ⟨φ, ψ, rfl⟩

private def valuation_ring_to_subalgebra_valuation_ring_extension (P : valuation_subring_data_reduced_basis_valuation k F) : Subalgebra k F :=
  { P.R.toSubring with algebraMap_mem' := P.h_algebra_map_mem_3 }

private theorem linear_combination_commutes_with_algebra_map {ι : Type} (b : Module.Basis ι k k') (c : ι →₀ k) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
      (c.mapRange (algebraMap k F) (map_zero _)) =
    algebraMap k' F' (Finsupp.linearCombination k b c) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i)) (fun _ => zero_smul _ _), map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply k k' F']

private theorem valuation_ring_extension_exists_valuation_ring_extension [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F'] (hM : valuation_multiplicative_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hE : linearly_disjoint_extension k F k' F')
    (P : valuation_subring_data_reduced_basis_valuation k F) : ∃ P' : valuation_subring_data_reduced_basis_valuation k' F', P'.R.comap (algebraMap F F') = P.R := by
  let b := Module.Basis.ofVectorSpace k k'
  have hli := linear_independent_preserved (F := F) (F' := F') hE b
  let f := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
    ((IsScalarTower.toAlgHom k F F').comp (valuation_ring_to_subalgebra_valuation_ring_extension P).val)
  let A : Subring F' := f.range.toSubring
  have hfA : ∀ x, f x ∈ A := fun x => ⟨x, rfl⟩
  have hRA : ∀ g ∈ P.R, algebraMap F F' g ∈ A := fun g hg => by
    have := hfA (1 ⊗ₜ ⟨g, hg⟩)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have h_mul_le_mul_20 : ∀ c : k', algebraMap k' F' c ∈ A := fun c => by
    have := hfA (c ⊗ₜ 1)
    simpa [f, Algebra.TensorProduct.productMap_apply_tmul] using this
  have coordinate_satisfies_H : P.to_fin_conversion P.frame_K_of_other_place = 1 := P.valuation_uniformizer_val hP
  have norm_nonneg_z : P.frame_K_of_other_place ≠ 0 := P.valuation_uniformizer_is_nonzero hP
  have h_coord_2 : P.frame_K_of_other_place ∈ P.R := (theta_spanning k F P _).mpr (Or.inr (by omega))
  have hI : Ideal.span {(⟨algebraMap F F' P.frame_K_of_other_place, hRA _ h_coord_2⟩ : A)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    rintro ⟨u, hu⟩
    have hmem : ((↑(u⁻¹ : Aˣ) : A) : F') ∈ f.range := ((u⁻¹ : Aˣ) : A).2
    obtain ⟨x, hx⟩ := (AlgHom.mem_range f).mp hmem
    have house_one_le_one_house_function_and_theta_polynomials : algebraMap F F' P.frame_K_of_other_place * f x = 1 := by
      have h1 := congrArg Subtype.val u.mul_inv
      rw [hu] at h1
      rw [hx]
      exact h1
    obtain ⟨φ, hφ⟩ := TensorProduct.eq_repr_basis_left b x
    let φ' := φ.mapRange (fun n : valuation_ring_to_subalgebra_valuation_ring_extension P => (n : F)) rfl
    have hfx : f x = φ.sum fun i n => algebraMap k' F' (b i) * algebraMap F F' (n : F) := by
      rw [← hφ, map_finsuppSum]
      rfl
    have hlc : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) (P.frame_K_of_other_place • φ') =
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i))
          ((b.repr 1).mapRange (algebraMap k F) (map_zero _)) := by
      rw [linear_combination_commutes_with_algebra_map, b.linearCombination_repr, map_one, map_smul, ← house_one_le_one_house_function_and_theta_polynomials, hfx,
        Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • algebraMap k' F' (b i))
          (fun _ => zero_smul _ _), Algebra.smul_def, Finsupp.mul_sum, Finsupp.mul_sum]
      unfold Finsupp.sum
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring
    have heq := hli hlc
    obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
      by_contra h
      push Not at h
      have : b.repr 1 = 0 := Finsupp.ext h
      exact one_ne_zero ((b.repr.map_eq_zero_iff).mp this)
    have hzi := congrArg (fun ψ => ψ i) heq
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply, φ'] at hzi
    have card_le_k : ((φ i : valuation_ring_to_subalgebra_valuation_ring_extension P) : F) ∈ P.R := (φ i).2
    by_cases h0 : ((φ i : valuation_ring_to_subalgebra_valuation_ring_extension P) : F) = 0
    · rw [h0, mul_zero] at hzi
      exact hi ((map_eq_zero_iff _ (algebraMap k F).injective).mp hzi.symm)
    · have independent_on_Z := (theta_spanning k F P _).mp card_le_k
      have h1 := hM k F P _ _ norm_nonneg_z h0
      rw [hzi, hC k F P _ hi] at h1
      rcases independent_on_Z with h | h
      · exact h0 h
      · omega
  obtain ⟨V, mem_v_all, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have a_subset_v : ∀ y ∈ A, y ∈ V := fun y hy => mem_v_all hy
  have hzV : algebraMap F F' P.frame_K_of_other_place ∈ V.nonunits :=
    hV ⟨_, Ideal.mem_span_singleton_self _, rfl⟩
  have h_not_in_v : (algebraMap F F' P.frame_K_of_other_place)⁻¹ ∉ V := by
    rcases (ValuationSubring.mem_nonunits_iff_or (A := V)).mp hzV with h | h
    · exact absurd h ((map_ne_zero _).mpr norm_nonneg_z)
    · exact h
  refine ⟨⟨V, fun c => a_subset_v _ (h_mul_le_mul_20 c), fun h => h_not_in_v (h ▸ ValuationSubring.mem_top _)⟩, ?_⟩
  ext g
  rw [ValuationSubring.mem_comap]
  change algebraMap F F' g ∈ V ↔ g ∈ P.R
  refine ⟨fun hg => ?_, fun hg => a_subset_v _ (hRA g hg)⟩
  by_contra h_g_le_n_2
  have not_upper_tail_sup : ¬ P.upper_tail_sup 0 g := fun h => h_g_le_n_2 ((theta_spanning k F P g).mpr h)
  have hg0 : g ≠ 0 := fun h => not_upper_tail_sup (Or.inl h)
  have hneg : P.to_fin_conversion g < 0 := by
    by_contra h
    exact not_upper_tail_sup (Or.inr (by omega))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, P.to_fin_conversion g = -((m : ℤ) + 1) := ⟨(-P.to_fin_conversion g - 1).toNat, by omega⟩
  have hu0 : g * P.frame_K_of_other_place ^ (m + 1) ≠ 0 := mul_ne_zero hg0 (pow_ne_zero _ norm_nonneg_z)
  have hu : P.to_fin_conversion (g * P.frame_K_of_other_place ^ (m + 1)) = 0 := by
    rw [hM k F P _ _ hg0 (pow_ne_zero _ norm_nonneg_z), P.valuation_nat_pow_scales hM norm_nonneg_z, hm, coordinate_satisfies_H]
    push_cast
    ring
  have h_u_in_r : (g * P.frame_K_of_other_place ^ (m + 1))⁻¹ ∈ P.R :=
    (theta_spanning k F P _).mpr (Or.inr (by rw [P.valuation_inv_negates hM hu0, hu]; norm_num))
  have fiber_product_construction : (P.frame_K_of_other_place)⁻¹ = g * P.frame_K_of_other_place ^ m * (g * P.frame_K_of_other_place ^ (m + 1))⁻¹ := by
    field_simp
    ring
  apply h_not_in_v
  rw [← map_inv₀, fiber_product_construction, map_mul, map_mul, map_pow]
  exact mul_mem (mul_mem hg (pow_mem (a_subset_v _ (hRA _ h_coord_2)) m)) (a_subset_v _ (hRA _ h_u_in_r))



section weighted_homogeneous_support_condition

variable [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F']

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] [alg_closed_char_zero_with_transcendental_ext k F]
  [alg_closed_char_zero_with_transcendental_ext k' F'] in
private theorem comap_membership_equivalence {P' : valuation_subring_data_reduced_basis_valuation k' F'} {P : valuation_subring_data_reduced_basis_valuation k F}
    (h : P'.R.comap (algebraMap F F') = P.R) {f : F} : algebraMap F F' f ∈ P'.R ↔ f ∈ P.R := by
  rw [← h, ValuationSubring.mem_comap]

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuation_zero_preserved_under_extension (hM : valuation_multiplicative_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    {P : valuation_subring_data_reduced_basis_valuation k F} (h : P'.R.comap (algebraMap F F') = P.R) {u : F} (hu : u ≠ 0)
    (h0 : P.to_fin_conversion u = 0) : P'.to_fin_conversion (algebraMap F F' u) = 0 := by
  have hu1 : u ∈ P.R := (theta_spanning k F P u).mpr (Or.inr h0.ge)
  have hu2 : u⁻¹ ∈ P.R := (theta_spanning k F P _).mpr (Or.inr (by rw [P.valuation_inv_negates hM hu, h0]; simp))
  have hu' : algebraMap F F' u ≠ 0 := (map_ne_zero _).mpr hu
  have h1 := ((theta_spanning k' F' P' _).mp ((comap_membership_equivalence h).mpr hu1)).resolve_left hu'
  have h2 := ((theta_spanning k' F' P' _).mp ((comap_membership_equivalence h).mpr hu2))
  rw [map_inv₀] at h2
  have h2 := h2.resolve_left (inv_ne_zero hu')
  rw [P'.valuation_inv_negates hM hu'] at h2
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuation_multiplicative_under_extension (hM : valuation_multiplicative_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    {P : valuation_subring_data_reduced_basis_valuation k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : f ≠ 0) :
    P'.to_fin_conversion (algebraMap F F' f) = P'.to_fin_conversion (algebraMap F F' P.frame_K_of_other_place) * P.to_fin_conversion f := by
  have hz := P.valuation_uniformizer_is_nonzero hP
  have coordinate_satisfies_H := P.valuation_uniformizer_val hP
  set m := P.to_fin_conversion f
  have hu : f * P.frame_K_of_other_place ^ (-m) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hz)
  have hu0 : P.to_fin_conversion (f * P.frame_K_of_other_place ^ (-m)) = 0 := by
    rw [hM k F P _ _ hf (zpow_ne_zero _ hz), P.valuation_int_pow_scales hM hz, coordinate_satisfies_H]; ring
  have hfe : f = (f * P.frame_K_of_other_place ^ (-m)) * P.frame_K_of_other_place ^ m := by
    rw [mul_assoc, ← zpow_add₀ hz]; simp
  have hz' : algebraMap F F' P.frame_K_of_other_place ≠ 0 := (map_ne_zero _).mpr hz
  rw [hfe, map_mul, hM k' F' P' _ _ ((map_ne_zero _).mpr hu) (by simpa using zpow_ne_zero m hz'),
    valuation_zero_preserved_under_extension hM theta_spanning h hu hu0, map_zpow₀, P'.valuation_int_pow_scales hM hz']
  ring

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuation_of_comap_element_ge_one (hM : valuation_multiplicative_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    {P : valuation_subring_data_reduced_basis_valuation k F} (h : P'.R.comap (algebraMap F F') = P.R) :
    1 ≤ P'.to_fin_conversion (algebraMap F F' P.frame_K_of_other_place) := by
  have hz := P.valuation_uniformizer_is_nonzero hP
  have coordinate_satisfies_H := P.valuation_uniformizer_val hP
  have hz' : algebraMap F F' P.frame_K_of_other_place ≠ 0 := (map_ne_zero _).mpr hz
  have hmem : P.frame_K_of_other_place ∈ P.R := (theta_spanning k F P _).mpr (Or.inr (by rw [coordinate_satisfies_H]; norm_num))
  have h0 := ((theta_spanning k' F' P' _).mp ((comap_membership_equivalence h).mpr hmem)).resolve_left hz'
  by_contra hlt
  have he : P'.to_fin_conversion (algebraMap F F' P.frame_K_of_other_place) = 0 := by omega
  have hinv : algebraMap F F' P.frame_K_of_other_place⁻¹ ∈ P'.R := by
    refine (theta_spanning k' F' P' _).mpr (Or.inr ?_)
    rw [map_inv₀, P'.valuation_inv_negates hM hz', he]; simp
  have := ((theta_spanning k F P _).mp ((comap_membership_equivalence h).mp hinv)).resolve_left (inv_ne_zero hz)
  rw [P.valuation_inv_negates hM hz, coordinate_satisfies_H] at this
  omega

omit [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F'] in
private theorem valuation_one_preserved_under_comap (hM : valuation_multiplicative_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'}
    {P : valuation_subring_data_reduced_basis_valuation k F} (h : P'.R.comap (algebraMap F F') = P.R) {f : F} (hf : P.upper_tail_sup 1 f) :
    P'.upper_tail_sup 1 (algebraMap F F' f) := by
  rcases hf with hf | hf
  · left; simp [hf]
  by_cases h0 : f = 0
  · left; simp [h0]
  right
  rw [valuation_multiplicative_under_extension hM theta_spanning hP h h0]
  have := valuation_of_comap_element_ge_one hM theta_spanning hP h
  nlinarith

variable {ι : Type} (b : Module.Basis ι k k')

private theorem linear_combination_nonzero_and_valuation_zero (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'} {P : valuation_subring_data_reduced_basis_valuation k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : ∀ i, P.upper_tail_sup 0 (φ i)) (j : ι)
    (hj : φ j ≠ 0) (hj0 : P.to_fin_conversion (φ j) = 0) :
    Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.to_fin_conversion (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) = 0 := by
  choose a ha using fun i => frobenius_root_in_base_field hM hA hC hP P (hφ i)
  set y := Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ
  set C : k' := ∑ i ∈ φ.support, a i • b i
  set D : F' := ∑ i ∈ φ.support, (φ i - algebraMap k F (a i)) • algebraMap k' F' (b i)
  have hy : y = algebraMap k' F' C + D := by
    simp only [y, C, D, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def (a i) (b i), map_mul, ← IsScalarTower.algebraMap_apply k k' F',
      IsScalarTower.algebraMap_apply k F F', Algebra.smul_def, Algebra.smul_def, map_sub]
    ring
  have haj : a j ≠ 0 := by
    intro h0
    have := ha j
    rw [h0, map_zero, sub_zero] at this
    have := this.resolve_left hj
    omega
  have valuation_compat_4 : C ≠ 0 := by
    intro h0
    have := (linearIndependent_iff'.mp b.linearIndependent) φ.support a h0 j
      (Finsupp.mem_support_iff.mpr hj)
    exact haj this
  have hD : P'.upper_tail_sup 1 D := by
    refine P'.valuation_sum_of_each_ge hA _ _ _ fun i _ => ?_
    rw [Algebra.smul_def]
    simpa using P'.field_valuation_mul hM (valuation_one_preserved_under_comap hM theta_spanning hP h (ha i)) (P'.zero_algebraMap hC (b i))
  have hnot : ¬ P'.upper_tail_sup 1 y := by
    intro hy1
    have h2 : P'.upper_tail_sup 1 (algebraMap k' F' C) := by
      have := P'.val_sub_valuation_algebraic_properties_3 hM hA hy1 hD
      rwa [hy, add_sub_cancel_right] at this
    exact valuation_compat_4 (P'.valuation_algebra_map_one_iff_zero hC h2)
  have hy0 : y ≠ 0 := fun h0 => hnot (Or.inl h0)
  refine ⟨hy0, ?_⟩
  have independent_on_Z : P'.upper_tail_sup 0 y := by
    rw [hy]; exact hA k' F' P' 0 _ _ (P'.zero_algebraMap hC C) (P'.val_mono_valuation_algebraic_properties_3 (by norm_num) hD)
  have h1 := independent_on_Z.resolve_left hy0
  have h2 : ¬ 1 ≤ P'.to_fin_conversion y := fun h' => hnot (Or.inr h')
  omega

private theorem valuation_scales_by_integer_m (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) {P' : valuation_subring_data_reduced_basis_valuation k' F'} {P : valuation_subring_data_reduced_basis_valuation k F}
    (h : P'.R.comap (algebraMap F F') = P.R) (φ : ι →₀ F) (hφ : φ ≠ 0) :
    ∃ m : ℤ, (∀ i, P.upper_tail_sup m (φ i)) ∧ (∃ j, φ j ≠ 0 ∧ P.to_fin_conversion (φ j) = m) ∧
      Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ ≠ 0 ∧
      P'.to_fin_conversion (Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ) =
        P'.to_fin_conversion (algebraMap F F' P.frame_K_of_other_place) * m := by
  have kernel_nonzero : φ.support.Nonempty := Finsupp.support_nonempty_iff.mpr hφ
  obtain ⟨j, hj, exists_orthogonal_nilpotent_element⟩ := φ.support.exists_min_image (fun i => P.to_fin_conversion (φ i)) kernel_nonzero
  have hj0 : φ j ≠ 0 := Finsupp.mem_support_iff.mp hj
  set m := P.to_fin_conversion (φ j)
  have independent_on_Z : ∀ i, P.upper_tail_sup m (φ i) := by
    intro i
    by_cases hi : φ i = 0
    · exact Or.inl hi
    · exact Or.inr (exists_orthogonal_nilpotent_element i (Finsupp.mem_support_iff.mpr hi))
  have hz := P.valuation_uniformizer_is_nonzero hP
  have coordinate_satisfies_H := P.valuation_uniformizer_val hP
  have obtain_decomp : P.to_fin_conversion (P.frame_K_of_other_place ^ (-m)) = -m := by rw [P.valuation_int_pow_scales hM hz, coordinate_satisfies_H]; ring
  set ψ := (P.frame_K_of_other_place ^ (-m)) • φ
  have hψ : ∀ i, P.upper_tail_sup 0 (ψ i) := by
    intro i
    have := P.field_valuation_mul hM (Or.inr obtain_decomp.ge : P.upper_tail_sup (-m) (P.frame_K_of_other_place ^ (-m))) (independent_on_Z i)
    simpa [ψ] using this
  have h_abs_val_pos : ψ j ≠ 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    exact mul_ne_zero (zpow_ne_zero _ hz) hj0
  have h_morphism_zero : P.to_fin_conversion (ψ j) = 0 := by
    simp only [ψ, Finsupp.smul_apply, smul_eq_mul]
    rw [hM k F P _ _ (zpow_ne_zero _ hz) hj0, obtain_decomp]; ring
  obtain ⟨hy0, hy⟩ := linear_combination_nonzero_and_valuation_zero b hM hA hC theta_spanning hP h ψ hψ j h_abs_val_pos h_morphism_zero
  have hrel : Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) φ =
      algebraMap F F' (P.frame_K_of_other_place ^ m) *
        Finsupp.linearCombination F (fun i => algebraMap k' F' (b i)) ψ := by
    rw [map_smul, ← Algebra.smul_def, smul_smul, ← zpow_add₀ hz]; simp
  have orth_nilpotent_prop : P.frame_K_of_other_place ^ m ≠ 0 := zpow_ne_zero _ hz
  refine ⟨m, independent_on_Z, ⟨j, hj0, rfl⟩, ?_, ?_⟩
  · rw [hrel]; exact mul_ne_zero ((map_ne_zero _).mpr orth_nilpotent_prop) hy0
  · rw [hrel, hM k' F' P' _ _ ((map_ne_zero _).mpr orth_nilpotent_prop) hy0, hy,
      valuation_multiplicative_under_extension hM theta_spanning hP h orth_nilpotent_prop, P.valuation_int_pow_scales hM hz, coordinate_satisfies_H]
    ring

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem valuation_level_unique {φ : ι →₀ F} {P : valuation_subring_data_reduced_basis_valuation k F} {m n : ℤ}
    (hm : (∀ i, P.upper_tail_sup m (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.to_fin_conversion (φ j) = m)
    (hn : (∀ i, P.upper_tail_sup n (φ i)) ∧ ∃ j, φ j ≠ 0 ∧ P.to_fin_conversion (φ j) = n) : m = n := by
  obtain ⟨hm1, j, hj, hjm⟩ := hm
  obtain ⟨hn1, l, hl, hln⟩ := hn
  have h1 := (hm1 l).resolve_left hl
  have h2 := (hn1 j).resolve_left hj
  omega

private theorem distinguished_valuation_equals_one (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation)
    (hP : valuation_surjective_reduced_basis_valuation) (hE : linearly_disjoint_extension k F k' F') {P' : valuation_subring_data_reduced_basis_valuation k' F'} {P : valuation_subring_data_reduced_basis_valuation k F}
    (h : P'.R.comap (algebraMap F F') = P.R) : P'.to_fin_conversion (algebraMap F F' P.frame_K_of_other_place) = 1 := by
  let b := Module.Basis.ofVectorSpace k k'
  obtain ⟨t, ht⟩ := hP k' F' P'
  obtain ⟨φ, ψ, hφψ⟩ := fraction_ring_element_as_quotient hE b t
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h0; rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at ht; exact absurd ht (by norm_num)
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact height_of_finite_family_nonneg hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact height_of_finite_family_nonneg hφψ
  obtain ⟨m, -, -, h1, h_coeff_eq_15⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h φ hφ
  obtain ⟨n, -, -, h2, h2'⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h ψ hψ
  rw [hφψ, P'.valuation_div_subtracts hM h1 h2, h_coeff_eq_15, h2', ← mul_sub] at ht
  exact Int.eq_one_of_mul_eq_one_right (by have := valuation_of_comap_element_ge_one hM theta_spanning hP h; omega) ht

end weighted_homogeneous_support_condition

private theorem prime_lift_minpoly_compat [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F'] (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hE : linearly_disjoint_extension k F k' F')
    (P' : valuation_subring_data_reduced_basis_valuation k' F') (P : valuation_subring_data_reduced_basis_valuation k F) (h : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.to_fin_conversion (algebraMap F F' f) = P.to_fin_conversion f := by
  by_cases hf : f = 0
  · simp [hf, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero]
  rw [valuation_multiplicative_under_extension hM theta_spanning hP h hf, distinguished_valuation_equals_one hM hA hC theta_spanning hP hE h, one_mul]

private theorem extension_uniqueness_valuation_ring_extension [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k' F'] (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation)
    (hC : valuation_trivial_on_base_reduced_basis_valuation) (theta_spanning : valuation_ring_characterization_reduced_basis_valuation) (hP : valuation_surjective_reduced_basis_valuation) (hE : linearly_disjoint_extension k F k' F')
    (P₁ P₂ : valuation_subring_data_reduced_basis_valuation k' F') (P : valuation_subring_data_reduced_basis_valuation k F) (h₁ : P₁.R.comap (algebraMap F F') = P.R)
    (h₂ : P₂.R.comap (algebraMap F F') = P.R) : P₁ = P₂ := by
  let b := Module.Basis.ofVectorSpace k k'
  apply valuation_subring_data_reduced_basis_valuation.divisor_eq_of_same_radical
  ext y
  rw [theta_spanning k' F' P₁ y, theta_spanning k' F' P₂ y]
  by_cases hy : y = 0
  · simp [hy, valuation_subring_data_reduced_basis_valuation.upper_tail_sup]
  obtain ⟨φ, ψ, hφψ⟩ := fraction_ring_element_as_quotient hE b y
  have hφ : φ ≠ 0 := by intro h0; rw [h0, map_zero, zero_div] at hφψ; exact hy hφψ
  have hψ : ψ ≠ 0 := by intro h0; rw [h0, map_zero, div_zero] at hφψ; exact hy hφψ
  obtain ⟨m₁, hm₁, term_lkoeuq, h_valuation_scales, h_val_scale_3⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h₁ φ hφ
  obtain ⟨n₁, hn₁, hn₁', h_val_scale_2, h_val_scale_bound⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h₁ ψ hψ
  obtain ⟨m₂, hm₂, valuation_scale_witness, -, h_val_scale⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h₂ φ hφ
  obtain ⟨n₂, hn₂, hn₂', -, h_val_scale_4⟩ := valuation_scales_by_integer_m b hM hA hC theta_spanning hP h₂ ψ hψ
  have hm := valuation_level_unique ⟨hm₁, term_lkoeuq⟩ ⟨hm₂, valuation_scale_witness⟩
  have hn := valuation_level_unique ⟨hn₁, hn₁'⟩ ⟨hn₂, hn₂'⟩
  have o₁ : P₁.to_fin_conversion y = m₁ - n₁ := by
    rw [hφψ, P₁.valuation_div_subtracts hM h_valuation_scales h_val_scale_2, h_val_scale_3, h_val_scale_bound, distinguished_valuation_equals_one hM hA hC theta_spanning hP hE h₁]; ring
  have o₂ : P₂.to_fin_conversion y = m₂ - n₂ := by
    rw [hφψ, P₂.valuation_div_subtracts hM h_valuation_scales h_val_scale_2, h_val_scale, h_val_scale_4, distinguished_valuation_equals_one hM hA hC theta_spanning hP hE h₂]; ring
  simp only [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, hy, false_or, o₁, o₂, hm, hn]

end valuation_ring_extension

theorem main_result_228 : prop_implication_chain_long_discrete_valuation_rings := by
  intro _ hM hA hC theta_spanning hP _ _ _ k F k' F' _ _ _ _ _ _ _ _ _ _ _ hF hF' hE
  refine ⟨fun P' => ?_, fun P => ?_⟩
  · by_cases htop : P'.R.comap (algebraMap F F') = ⊤
    · right
      intro f
      refine (theta_spanning k' F' P' _).mp ?_
      have : f ∈ P'.R.comap (algebraMap F F') := by rw [htop]; exact ValuationSubring.mem_top f
      exact ValuationSubring.mem_comap.mp this
    · left
      let P : valuation_subring_data_reduced_basis_valuation k F :=
        { R := P'.R.comap (algebraMap F F')
          h_algebra_map_mem_3 := fun c => by
            rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
              IsScalarTower.algebraMap_apply k k' F']
            exact P'.h_algebra_map_mem_3 _
          ne_top := htop }
      exact ⟨P, rfl, valuation_ring_extension.prime_lift_minpoly_compat hM hA hC theta_spanning hP hE P' P rfl⟩
  · obtain ⟨P', hP'⟩ := valuation_ring_extension.valuation_ring_extension_exists_valuation_ring_extension hM hC theta_spanning hP hE P
    exact ⟨P', hP', fun Q hQ => valuation_ring_extension.extension_uniqueness_valuation_ring_extension hM hA hC theta_spanning hP hE Q P' P hQ hP'⟩

end bounded_height_framework.reduced_basis_valuation
