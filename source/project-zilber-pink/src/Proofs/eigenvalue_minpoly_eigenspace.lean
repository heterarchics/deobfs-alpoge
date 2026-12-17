import Mathlib
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
open Matrix data_bundle_almost_complex_lattice_automorphic
open Top (filtration_structure_filtration_weight_decomposition)
open frobenius_lift_framework (rule_entry)
open filtration_structure_module_map_teichmuller_2 (is_maximal_toroidal_subalgebra is_toroidal_homomorphism)


theorem linear_indep_preserved_under_complexification_galois_descent_and_valuation_bounds {n : ℕ} {ι : Type} (v : ι → vec_2 n ℚ) (boolean_component_weight : LinearIndependent ℚ v) :
    LinearIndependent ℂ (fun i => fun k => ((v i k : ℚ) : ℂ)) := by
  rw [linearIndependent_iff'] at boolean_component_weight ⊢
  intro s g hg i hi
  by_contra kernel_nonzero
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℚ ℂ, φ (g i) ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact kernel_nonzero ((Module.forall_dual_apply_eq_zero_iff ℚ (g i)).1 h)
  refine hφ (boolean_component_weight s (fun j => φ (g j)) ?_ i hi)
  funext k
  have hk := congrFun hg k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk ⊢
  have h2 := congrArg φ hk
  rw [map_sum, map_zero] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (g j), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eigenspace_dim_sum_bound {n : ℕ} (A : sq_matrix n ℂ) (S : Finset ℂ) :
    ∑ b ∈ S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b) ≤ n := by
  classical
  have hind : iSupIndep fun b : S => Module.End.eigenspace (Matrix.toLin' A) (b : ℂ) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.toLin' A)).comp Subtype.val_injective
  have hinj := hind.dfinsupp_lsum_injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  have e : Module.finrank ℂ (Π₀ b : S, (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))) =
      ∑ b : S, Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ)) :=
    Module.finrank_directSum ℂ fun b : S => (Module.End.eigenspace (Matrix.toLin' A) (b : ℂ))
  rw [e, Finset.sum_coe_sort S (fun b => Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) b))] at hle
  exact hle

theorem eigenvalue_from_minpoly_root {n : ℕ} (δ : sq_matrix n ℚ) {b : ℂ} (hb : b ∈ (minpoly ℚ δ).rootSet ℂ) :
    ∃ z : vec_2 n ℂ, z ≠ 0 ∧ δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z := by
  have bounded_integral_power_and_root : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).IsRoot b := by
    rw [Polynomial.mem_rootSet] at hb
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hb.2
  obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
  have hc : (δ.map (Rat.castHom ℂ)).charpoly.IsRoot b := by
    rw [Matrix.charpoly_map, hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul]
    rw [show algebraMap ℚ ℂ = Rat.castHom ℂ from rfl] at bounded_integral_power_and_root
    rw [bounded_integral_power_and_root.eq_zero, zero_mul]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hc
  obtain ⟨z, norm_nonneg_z, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hc
  refine ⟨z, norm_nonneg_z, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hz
  have hs : (Matrix.scalar (Fin n) b) *ᵥ z = b • z := by
    ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  rw [hs] at hz
  exact hz.symm

theorem eigenvalue_implies_minpoly_root {n : ℕ} (δ : sq_matrix n ℚ) {b : ℂ} {z : vec_2 n ℂ} (norm_nonneg_z : z ≠ 0)
    (hz : δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z) : b ∈ (minpoly ℚ δ).rootSet ℂ := by
  have house_pow_le_pow_house : ∀ k : ℕ, (δ.map (Rat.cast : ℚ → ℂ)) ^ k *ᵥ z = b ^ k • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hz, smul_smul, pow_succ]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : Polynomial ℚ, (Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) P) *ᵥ z = (Polynomial.aeval b P) • z := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, Matrix.add_mulVec, hP, hQ, add_smul]
    | monomial k r =>
      rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Matrix.mulVec_mulVec, house_pow_le_pow_house, Matrix.mulVec_smul]
      rw [show (algebraMap ℚ (sq_matrix n ℂ)) r = (r : ℂ) • (1 : sq_matrix n ℂ) by
        rw [Algebra.algebraMap_eq_smul_one]; rw [← Rat.cast_smul_eq_qsmul ℂ]]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      simp [mul_comm]
  have hA : Polynomial.aeval (δ.map (Rat.cast : ℚ → ℂ)) (minpoly ℚ δ) = 0 := by
    have := minpoly.aeval ℚ δ
    have h2 := congrArg (Rat.castHom ℂ).mapMatrix this
    rw [map_zero] at h2
    rw [← h2]
    exact (Polynomial.aeval_algHom_apply (AlgHom.mapMatrix (Algebra.ofId ℚ ℂ)) δ (minpoly ℚ δ)).trans rfl
  have := homogeneous_form_eval_diophantine_approximation_main_2 (minpoly ℚ δ)
  rw [hA, Matrix.zero_mulVec] at this
  have h0 : Polynomial.aeval b (minpoly ℚ δ) = 0 := by
    by_contra h
    exact norm_nonneg_z (by simpa [h] using this.symm)
  exact (Polynomial.mem_rootSet).2 ⟨minpoly.ne_zero (Matrix.isIntegral δ), h0⟩

theorem matrix_vec_mul_commutes_with_rat_cast {n : ℕ} (δ : sq_matrix n ℚ) (v : vec_2 n ℚ) :
    δ.map (Rat.cast : ℚ → ℂ) *ᵥ (fun k => ((v k : ℚ) : ℂ)) = fun k => (((δ *ᵥ v) k : ℚ) : ℂ) := by
  ext k; simp [Matrix.mulVec, dotProduct]

theorem eigenspace_structure_from_separable_minpoly {n : ℕ} (δ : sq_matrix n ℚ) (𝔱 : nat_le_mul_class n) (h1 : ∀ a ∈ 𝔱, δ *ᵥ a = a) (hsep : (minpoly ℚ δ).Separable)
    (total_coeff_degree : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱) :
    (∀ b : ℂ, b ≠ 1 → ∀ z z' : vec_2 n ℂ, z ≠ 0 → δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = b • z →
      δ.map (Rat.cast : ℚ → ℂ) *ᵥ z' = b • z' → ∃ c : ℂ, z' = c • z) ∧
    (∀ z : vec_2 n ℂ, δ.map (Rat.cast : ℚ → ℂ) *ᵥ z = z →
      z ∈ Submodule.span ℂ ((fun a : vec_2 n ℚ => fun k => ((a k : ℚ) : ℂ)) '' (𝔱 : Set (vec_2 n ℚ)))) := by
  classical
  set A := δ.map (Rat.cast : ℚ → ℂ) with hA
  set E : ℂ → Submodule ℂ (vec_2 n ℂ) := fun b => Module.End.eigenspace (Matrix.toLin' A) b with hE
  have generalized_eigenspace_mem_iff : ∀ b z, z ∈ E b ↔ A *ᵥ z = b • z := fun b z => by
    simp [E, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  set R := ((minpoly ℚ δ).rootSet ℂ).toFinset with h_has_fderiv_3
  have hR : R.card = (minpoly ℚ δ).natDegree := by
    rw [Set.toFinset_card]; exact Polynomial.card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hpos : ∀ b ∈ R, 1 ≤ Module.finrank ℂ (E b) := fun b hb => by
    obtain ⟨z, norm_nonneg_z, hz⟩ := eigenvalue_from_minpoly_root δ (Set.mem_toFinset.1 hb)
    exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨z, (generalized_eigenspace_mem_iff b z).2 hz⟩, by simpa using norm_nonneg_z⟩
  have independent_on_Z : ∀ s ⊆ R, s.card ≤ ∑ b ∈ s, Module.finrank ℂ (E b) := fun s hs => by
    rw [Finset.card_eq_sum_ones]; exact Finset.sum_le_sum fun b hb => hpos b (hs hb)
  set w := fun i : Fin (Module.finrank ℚ 𝔱) => fun k => ((((Module.finBasis ℚ 𝔱 i : 𝔱) : vec_2 n ℚ) k : ℚ) : ℂ) with hw
  have hwi : LinearIndependent ℂ w :=
    linear_indep_preserved_under_complexification_galois_descent_and_valuation_bounds _ ((Module.finBasis ℚ 𝔱).linearIndependent.map' 𝔱.subtype (Submodule.ker_subtype 𝔱))
  set multiplicative_submultiplicative := Submodule.span ℂ (Set.range w) with h_span_def_2
  have hSp : Module.finrank ℂ multiplicative_submultiplicative = Module.finrank ℚ 𝔱 := by rw [finrank_span_eq_card hwi, Fintype.card_fin]
  have h_span_le_2 : multiplicative_submultiplicative ≤ E 1 := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, generalized_eigenspace_mem_iff, one_smul, hw]
    simp only
    rw [matrix_vec_mul_commutes_with_rat_cast, h1 _ (Module.finBasis ℚ 𝔱 i).2])
  have h_factorization_13 : Module.finrank ℂ (E 1) + ∑ b ∈ R.erase 1, Module.finrank ℂ (E b) ≤ n := by
    have := eigenspace_dim_sum_bound A (insert 1 (R.erase 1))
    rw [Finset.sum_insert (Finset.notMem_erase 1 R)] at this
    exact this
  have hcard : (minpoly ℚ δ).natDegree - 1 ≤ (R.erase 1).card := by
    have := Finset.pred_card_le_card_erase (s := R) (a := 1); omega
  have h_independent_on_z := independent_on_Z (R.erase 1) (Finset.erase_subset 1 R)
  have h_finrank_bound : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (E 1) := hSp ▸ Submodule.finrank_mono h_span_le_2
  constructor
  · intro b hb z z' norm_nonneg_z hz hz'
    have h_ceil_bound_4 : b ∈ R.erase 1 := Finset.mem_erase.2 ⟨hb, Set.mem_toFinset.2 (eigenvalue_implies_minpoly_root δ norm_nonneg_z hz)⟩
    have padic_val_bound : Module.finrank ℂ (E b) ≤ 1 := by
      by_contra hlt
      have h2 : 2 ≤ Module.finrank ℂ (E b) := by omega
      have h3 := independent_on_Z ((R.erase 1).erase b) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      have h4 := Finset.add_sum_erase (R.erase 1) (fun c => Module.finrank ℂ (E c)) h_ceil_bound_4
      have h5 := Finset.card_erase_add_one h_ceil_bound_4
      omega
    have h_coeff_eq_15 : Module.finrank ℂ (E b) = 1 := le_antisymm padic_val_bound (hpos b (Finset.mem_of_mem_erase h_ceil_bound_4))
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨z, (generalized_eigenspace_mem_iff b z).2 hz⟩ : E b) (by simpa using norm_nonneg_z)).1 h_coeff_eq_15
      ⟨z', (generalized_eigenspace_mem_iff b z').2 hz'⟩
    refine ⟨c, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm
  · intro z hz
    have fourier_parity : Module.finrank ℂ (E 1) ≤ Module.finrank ℚ 𝔱 := by omega
    have heq : multiplicative_submultiplicative = E 1 := Submodule.eq_of_le_of_finrank_le h_span_le_2 (by rw [hSp]; exact fourier_parity)
    have coordinate_satisfies_H : z ∈ E 1 := (generalized_eigenspace_mem_iff 1 z).2 (by rw [one_smul]; exact hz)
    rw [← heq] at coordinate_satisfies_H
    refine Submodule.span_mono ?_ coordinate_satisfies_H
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (Module.finBasis ℚ 𝔱 i).2, rfl⟩

theorem ad_is_additive_and_linear {n : ℕ} (L : structure_alt_jac n) (R : Type) [CommRing R] (x y : vec_2 n R) (r : R) :
    ad L R (x + y) = ad L R x + ad L R y ∧ ad L R (r • x) = r • ad L R x := by
  constructor
  · simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  · simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_commutes_with_rat_to_real_embedding {n : ℕ} (L : structure_alt_jac n) (b a : vec_2 n ℚ) :
    ad L ℝ (int_to_rat_coe b) *ᵥ int_to_rat_coe a = int_to_rat_coe (ad L ℚ b *ᵥ a) := by
  ext i
  simp only [int_to_rat_coe, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast]

theorem ad_annihilates_complement {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hm : is_maximal_toroidal_subalgebra D 𝔱 x) {z : vec_2 D.n ℝ} (hz : z ∈ real_span_lie 𝔱) :
    ad D.L ℝ x *ᵥ z = 0 := by
  have hx := hm.1.2.2
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad D.L ℝ (int_to_rat_coe b) *ᵥ int_to_rat_coe a = 0 := fun a ha b hb => by
    rw [ad_commutes_with_rat_to_real_embedding, (hm.2 a).1 ha b hb]; ext; simp [int_to_rat_coe]
  have le_one_of_le_enum : ∀ a ∈ 𝔱, ∀ y ∈ real_span_lie 𝔱, ad D.L ℝ y *ᵥ int_to_rat_coe a = 0 := fun a ha y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨b, hb, rfl⟩ := hy; exact base a ha b hb
    | zero => simp [ad]
    | add y y' _ _ h h' => rw [(ad_is_additive_and_linear D.L ℝ y y' 1).1, Matrix.add_mulVec, h, h', add_zero]
    | smul r y _ h => rw [(ad_is_additive_and_linear D.L ℝ y y r).2, Matrix.smul_mulVec, h, smul_zero]
  have mixed_sub : ∀ a ∈ 𝔱, ad D.L ℝ x *ᵥ int_to_rat_coe a = 0 := fun a ha => le_one_of_le_enum a ha x hx
  clear hm
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, rfl⟩ := hy; exact mixed_sub a ha
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
  | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]

theorem sd_vanishes_on_special_element {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hm : is_maximal_toroidal_subalgebra D 𝔱 x) : D.sd x = 0 := by
  have hx := hm.1
  have hle : D.minimal_sub_object x ≤ 𝔱 := sInf_le ⟨hx.2.1, hx.2.2⟩
  have hrs : real_span_lie (D.minimal_sub_object x) ≤ real_span_lie 𝔱 := Submodule.span_mono (Set.image_mono hle)
  have h_cone_admissibility : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hx.1
  have hbot : real_span_lie (D.minimal_sub_object x) ⊓ D.pp x = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨coordinate_satisfies_H, hz2⟩
    obtain ⟨w, rfl⟩ := hz2
    have h0 : ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w) = 0 := ad_annihilates_complement hm (hrs coordinate_satisfies_H)
    have e : (ad D.L ℝ x).mulVecLin w = -((ad D.L ℝ x) *ᵥ (ad D.L ℝ x *ᵥ (ad D.L ℝ x *ᵥ w))) := by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_two, ← pow_succ, h_cone_admissibility.1,
        Matrix.neg_mulVec, neg_neg]
    rw [Submodule.mem_bot, e, h0, Matrix.mulVec_zero, neg_zero]
  unfold data_bundle_almost_complex_lattice_automorphic.sd data_bundle_almost_complex_lattice_automorphic.product_height
  rw [hbot, finrank_bot, Nat.zero_div]

theorem fixed_element_invariant_under_map {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hm : is_maximal_toroidal_subalgebra D 𝔱 x) {δ : sq_matrix D.n ℚ} (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    matrix_degree_bounded.transpose_2 δ x = x := by
  have hx := hm.1.2.2
  show δ.map (Rat.cast : ℚ → ℝ) *ᵥ x = x
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have e : δ.map (Rat.cast : ℚ → ℝ) *ᵥ int_to_rat_coe a = int_to_rat_coe (δ *ᵥ a) := by ext i; simp [int_to_rat_coe, Matrix.mulVec, dotProduct]
    rw [e, hδ a ha]
  | zero => simp
  | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h']
  | smul r y _ h => rw [Matrix.mulVec_smul, h]


theorem nonarchimedean_absval_integral_bound {ν : AbsoluteValue ℂ ℝ} (le_add_dup : IsNonarchimedean ν) {b : ℂ} (hb : IsIntegral ℤ b) : ν b ≤ 1 := by
  by_contra h
  have h1 : 1 < ν b := not_le.1 h
  have hz : ∀ c : ℤ, ν c ≤ 1 := fun c => le_add_dup.apply_intCast_le_one (by simp) (map_one ν) (fun a => map_neg_eq_map ν a)
  obtain ⟨P, hm, hP⟩ := hb
  have hn : 0 < P.natDegree := by
    by_contra h0
    have k_nonneg : P.natDegree = 0 := by omega
    have hc := hm.coeff_natDegree
    rw [k_nonneg] at hc
    have hP1 : P = 1 := by rw [Polynomial.eq_C_of_natDegree_eq_zero k_nonneg, hc, map_one]
    rw [hP1] at hP
    simp at hP
  have e : (P.aeval b) = 0 := by simpa [Polynomial.aeval_def] using hP
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at e
  have e2 : b ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i • b ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact e
  obtain ⟨i, hi, hle⟩ := le_add_dup.finset_image_add_of_nonempty (Finset.nonempty_range_iff.2 hn.ne')
    (g := fun i => P.coeff i • b ^ i)
  have hi' : i < P.natDegree := Finset.mem_range.1 hi
  have h3 : ν (P.coeff i • b ^ i) ≤ ν b ^ i := by
    rw [zsmul_eq_mul, map_mul, map_pow]
    calc ν (P.coeff i : ℂ) * ν b ^ i ≤ 1 * ν b ^ i := by gcongr; exact hz _
      _ = ν b ^ i := one_mul _
  have h4 : ν b ^ i < ν b ^ P.natDegree := pow_lt_pow_right₀ h1 hi'
  have h5 := congrArg ν e2
  rw [map_neg_eq_map, map_pow] at h5
  linarith

theorem unit_valuation_on_coprime {p : ℕ} (v : rule_entry p) {m : ℕ} (hm : ¬ p ∣ m) : v.ν m = 1 := by
  have hcop : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd v.hp.1).2 hm
  have hg := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hg
  have e : (1 : ℂ) = (p : ℂ) * (Nat.gcdA p m : ℂ) + (m : ℂ) * (Nat.gcdB p m : ℂ) := by exact_mod_cast hg
  have hz : ∀ c : ℤ, v.ν c ≤ 1 := fun c =>
    v.le_add_dup.apply_intCast_le_one (by simp) (map_one v.ν) (fun a => map_neg_eq_map v.ν a)
  have h_convolution_2 : v.ν m ≤ 1 := by exact_mod_cast hz m
  have hp1 : v.ν p < 1 := by
    rw [v.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.hp.1.one_lt)
  have h1 := v.le_add_dup ((p : ℂ) * (Nat.gcdA p m : ℂ)) ((m : ℂ) * (Nat.gcdB p m : ℂ))
  rw [← e, map_one, map_mul, map_mul] at h1
  have ha := hz (Nat.gcdA p m)
  have hb := hz (Nat.gcdB p m)
  refine le_antisymm h_convolution_2 ?_
  rcases le_max_iff.1 h1 with h | h
  · exfalso
    have : v.ν p * v.ν (Nat.gcdA p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) ha) hp1
    linarith
  · by_contra hlt
    have : v.ν m * v.ν (Nat.gcdB p m) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (v.ν.nonneg _) hb) (not_le.1 hlt)
    linarith

theorem scale_to_integral_integer {z : ℂ} (hz : IsIntegral ℚ z) : ∃ d : ℕ, 0 < d ∧ IsIntegral ℤ ((d : ℂ) * z) := by
  obtain ⟨y, hy0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 hz.isAlgebraic).exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, ?_⟩
  rw [zsmul_eq_mul] at hy
  rcases Int.natAbs_eq y with h | h
  · rw [h] at hy; simpa using hy
  · rw [h] at hy
    have := hy.neg
    simpa using this


open frobenius_lift_framework (map_int_to_rat)

theorem unit_valuation_fixes_elements {p : ℕ} {v : rule_entry p} {k : filtration_structure_filtration_weight_decomposition} (h : One v k) : ∀ a ∈ k, v.σ a = a := by
  intro a ha
  have hle : ∀ ε : ℝ, 0 < ε → v.ν (v.σ a - a) < ε := by
    intro ε hε
    obtain ⟨q, hq⟩ := h.2 a ha ε hε
    have e1 : v.σ a - a = v.σ (a - q) + -(a - q) := by rw [map_sub, map_ratCast]; ring
    rw [e1]
    calc v.ν (v.σ (a - q) + -(a - q)) ≤ max (v.ν (v.σ (a - q))) (v.ν (-(a - q))) := v.le_add_dup _ _
      _ < ε := by rw [(v.fr _).1, map_neg_eq_map, max_self]; exact hq
  have h0 : v.ν (v.σ a - a) = 0 := by
    by_contra kernel_nonzero
    exact lt_irrefl _ (hle _ (lt_of_le_of_ne (v.ν.nonneg _) (Ne.symm kernel_nonzero)))
  exact sub_eq_zero.1 (v.ν.eq_zero.1 h0)

theorem denominator_cleared_by_multiple (r : ℚ) {d : ℕ} (h : r.den ∣ d) : ((d : ℚ) * r).den = 1 := by
  obtain ⟨t, rfl⟩ := h
  have e : ((r.den * t : ℕ) : ℚ) * r = ((t * r.num : ℤ) : ℚ) := by
    push_cast; rw [← Rat.mul_den_eq_num]; ring
  rw [e]; exact Rat.den_intCast _

theorem matrix_vec_mul_commutes_with_real_to_complex {n : ℕ} (A : sq_matrix n ℝ) (v : vec_2 n ℝ) :
    A.map (fun r : ℝ => (r : ℂ)) *ᵥ unit_conjugate v = unit_conjugate (A *ᵥ v) := by
  ext i; simp [unit_conjugate, Matrix.mulVec, dotProduct]

theorem ad_complex_map_of_real_galois_descent_and_valuation_bounds {n : ℕ} (L : structure_alt_jac n) (x : vec_2 n ℝ) :
    ad L ℂ (unit_conjugate x) = (ad L ℝ x).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [ad, unit_conjugate, Matrix.sum_apply]

theorem ad_real_map_of_rational {n : ℕ} (L : structure_alt_jac n) (a : vec_2 n ℚ) :
    ad L ℝ (int_to_rat_coe a) = (ad L ℚ a).map (Rat.cast : ℚ → ℝ) := by
  ext i j; simp [ad, int_to_rat_coe, Matrix.sum_apply]

theorem complexify_rational_map {n : ℕ} (δ : sq_matrix n ℚ) :
    matrix_degree_bounded.le_pow_base_bound δ = (δ.map (Rat.cast : ℚ → ℝ)).map (fun r : ℝ => (r : ℂ)) := by
  ext i j; simp [matrix_degree_bounded.le_pow_base_bound]

theorem integer_matrix_mul_commute_coe {n : ℕ} (B : sq_matrix n ℤ) (v : vec_2 n ℤ) : map_int_to_rat B *ᵥ cast_vec_int_to_rat v = cast_vec_int_to_rat (B *ᵥ v) := by
  ext i; simp [map_int_to_rat, cast_vec_int_to_rat, Matrix.mulVec, dotProduct]

theorem rational_scalar_commutes_with_real_adjoint {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hm : is_maximal_toroidal_subalgebra D 𝔱 x) {δ : sq_matrix D.n ℚ}
    (hH : ∀ a, δ * ad D.L ℚ a = ad D.L ℚ (δ *ᵥ a) * δ) (hδ : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    δ.map (Rat.cast : ℚ → ℝ) * ad D.L ℝ x = ad D.L ℝ x * δ.map (Rat.cast : ℚ → ℝ) := by
  have hx := hm.1.2.2
  clear hm
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (hH a)
    rw [map_mul, map_mul, hδ a ha] at h2
    rw [ad_real_map_of_rational]; exact h2
  | zero => simp [ad]
  | add y y' _ _ h h' => rw [(ad_is_additive_and_linear D.L ℝ y y' 1).1, Matrix.mul_add, Matrix.add_mul, h, h']
  | smul r y _ h => rw [(ad_is_additive_and_linear D.L ℝ y y r).2, Matrix.mul_smul, Matrix.smul_mul, h]

theorem eigenvalue_weight_existence {D : data_bundle_almost_complex_lattice_automorphic} {𝔱 : nat_le_mul_class D.n} {x : vec_2 D.n ℝ} (hm : is_maximal_toroidal_subalgebra D 𝔱 x) {δ₀ : sq_matrix D.n ℚ} (hs : good_element_structure_valuation_integral_closure_convergence D 𝔱 δ₀) :
    ∃ wt : ℂ → ℤ, ∀ z b, matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z → ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = (wt b : ℂ) • z := by
  classical
  obtain ⟨⟨h_homogeneous_in_ideal_2, -, hfix⟩, -, hsep, total_coeff_degree⟩ := hs
  have hL := eigenspace_structure_from_separable_minpoly δ₀ 𝔱 hfix hsep total_coeff_degree
  have hI : ∀ z, ad D.L ℂ (Complex.I • unit_conjugate x) *ᵥ z = Complex.I • (ad D.L ℂ (unit_conjugate x) *ᵥ z) := fun z => by
    rw [(ad_is_additive_and_linear D.L ℂ (unit_conjugate x) (unit_conjugate x) Complex.I).2, Matrix.smul_mulVec]
  have hcomm : matrix_degree_bounded.le_pow_base_bound δ₀ * ad D.L ℂ (unit_conjugate x) = ad D.L ℂ (unit_conjugate x) * matrix_degree_bounded.le_pow_base_bound δ₀ := by
    have h2 := congrArg Complex.ofRealHom.mapMatrix (rational_scalar_commutes_with_real_adjoint hm h_homogeneous_in_ideal_2.1 hfix)
    rw [map_mul, map_mul] at h2
    rw [ad_complex_map_of_real_galois_descent_and_valuation_bounds, complexify_rational_map]; exact h2
  have coeff_map_3 : ad D.L ℂ (unit_conjugate x) ^ 3 = -ad D.L ℂ (unit_conjugate x) := by
    have h_cone_admissibility : x ∈ special_mu_set D.L := connectedComponentIn_subset _ _ hm.1.1
    have h2 := congrArg Complex.ofRealHom.mapMatrix h_cone_admissibility.1
    rw [map_pow, map_neg] at h2
    rw [ad_complex_map_of_real_galois_descent_and_valuation_bounds]; exact h2
  have h1 : ∀ z, matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = z → ad D.L ℂ (unit_conjugate x) *ᵥ z = 0 := fun z hz => by
    have exists_integer_valued_element_sharing_kernel := hL.2 z hz
    clear hz
    induction exists_integer_valued_element_sharing_kernel using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      show ad D.L ℂ (unit_conjugate x) *ᵥ (fun k => ((a k : ℚ) : ℂ)) = 0
      have e : (fun k => ((a k : ℚ) : ℂ)) = unit_conjugate (int_to_rat_coe a) := by ext; simp [unit_conjugate, int_to_rat_coe]
      rw [e, ad_complex_map_of_real_galois_descent_and_valuation_bounds, matrix_vec_mul_commutes_with_real_to_complex, ad_annihilates_complement hm (Submodule.subset_span ⟨a, ha, rfl⟩)]
      ext; simp [unit_conjugate]
    | zero => simp
    | add y y' _ _ h h' => rw [Matrix.mulVec_add, h, h', add_zero]
    | smul r y _ h => rw [Matrix.mulVec_smul, h, smul_zero]
  have key : ∀ b : ℂ, b ≠ 1 → ∀ z : vec_2 D.n ℂ, z ≠ 0 → matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z →
      ∃ k : ℤ, Complex.I • (ad D.L ℂ (unit_conjugate x) *ᵥ z) = (k : ℂ) • z := by
    intro b hb z norm_nonneg_z hz
    set A := ad D.L ℂ (unit_conjugate x) with hA
    have h_det_eq : matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ (A *ᵥ z) = b • (A *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_smul]
    obtain ⟨l, hl⟩ := hL.1 b hb z (A *ᵥ z) norm_nonneg_z hz h_det_eq
    have g_inverse_lipschitz : A ^ 3 *ᵥ z = A *ᵥ (A *ᵥ (A *ᵥ z)) := by
      simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have h3 : A ^ 3 *ᵥ z = (l * l * l) • z := by
      rw [g_inverse_lipschitz, hl, Matrix.mulVec_smul, hl, smul_smul, Matrix.mulVec_smul, hl, smul_smul]
    have h_g3_fixed : A ^ 3 *ᵥ z = (-l) • z := by rw [coeff_map_3, Matrix.neg_mulVec, hl, neg_smul]
    have h_witness_50 : l * l * l = -l := smul_left_injective ℂ norm_nonneg_z (h3.symm.trans h_g3_fixed)
    have hk : ∃ k : ℤ, Complex.I * l = k := by
      have h4 : l * (l ^ 2 + 1) = 0 := by linear_combination h_witness_50
      rcases mul_eq_zero.1 h4 with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · have h5 : (Complex.I * l - 1) * (Complex.I * l + 1) = 0 := by
          linear_combination (-1 : ℂ) * h + l ^ 2 * Complex.I_sq
        rcases mul_eq_zero.1 h5 with reduction_coordinate_height_dichotomy | reduction_coordinate_height_dichotomy
        · exact ⟨1, by push_cast; linear_combination reduction_coordinate_height_dichotomy⟩
        · exact ⟨-1, by push_cast; linear_combination reduction_coordinate_height_dichotomy⟩
    obtain ⟨k, hk⟩ := hk
    exact ⟨k, by rw [hl, smul_smul, hk]⟩
  have cubic_diophantine_bound_for_helper_fn : ∀ b : ℂ, ∃ k : ℤ, ∀ z, matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z = b • z →
      Complex.I • (ad D.L ℂ (unit_conjugate x) *ᵥ z) = (k : ℂ) • z := by
    intro b
    by_cases hb : b = 1
    · refine ⟨0, fun z hz => ?_⟩
      rw [h1 z (by rw [hz, hb, one_smul]), smul_zero]; simp
    · by_cases hex : ∃ z₀ : vec_2 D.n ℂ, z₀ ≠ 0 ∧ matrix_degree_bounded.le_pow_base_bound δ₀ *ᵥ z₀ = b • z₀
      · obtain ⟨z₀, hz₀, h_witness_14⟩ := hex
        obtain ⟨k, hk⟩ := key b hb z₀ hz₀ h_witness_14
        refine ⟨k, fun z hz => ?_⟩
        obtain ⟨c, hc⟩ := hL.1 b hb z₀ z hz₀ h_witness_14 hz
        rw [hc, Matrix.mulVec_smul, smul_comm Complex.I c, hk, smul_comm c]
      · refine ⟨0, fun z hz => ?_⟩
        by_cases norm_nonneg_z : z = 0
        · simp [norm_nonneg_z]
        · exact absurd ⟨z, norm_nonneg_z, hz⟩ hex
  choose wt hwt using cubic_diophantine_bound_for_helper_fn
  exact ⟨wt, fun z b hz => by rw [hI]; exact hwt b z hz⟩

theorem base_case_trivial_galois_descent_and_valuation_bounds (D : data_bundle_almost_complex_lattice_automorphic) : matrix_degree_bounded.multiplier_structure D D 1 1 := by
  have h1 : (1 : sq_matrix D.n ℚ).map (Rat.cast : ℚ → ℝ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  refine ⟨one_pos, ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, 1,
    ⟨fun a => by simp, fun y hy => by rw [h1, Matrix.one_mulVec]; exact hy⟩, Matrix.mul_one 1, Matrix.mul_one 1,
    fun i j => ⟨?_, ?_⟩⟩
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp
  · rw [Nat.cast_one, one_mul, Matrix.one_apply]; split_ifs <;> simp

theorem holds_galois_descent_and_valuation_bounds : implies_pseudo_eigencondition := by
  intro h_pow_le_2 h_is_separable_2 h_intro_var_41 intro_hypothesis_6 h_set_4 S special_elem_exists D generic_point_eq
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := special_elem_exists D generic_point_eq
  obtain ⟨c₁, -, hF⟩ := h_set_4 D (S.C D) g generic_point_eq
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨h_homogeneous_in_ideal_2, differentiability_of_matrix_determinant, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 differentiability_of_matrix_determinant
  have hX : x ∈ D.X := hm.1.1
  have pred_trace : matrix_degree_bounded.transpose_2 δ₀ x = x := fixed_element_invariant_under_map hm hfix
  have homogeneous_submodule : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := h_homogeneous_in_ideal_2.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := pred_trace
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have term_igydaf : D.Hom D δ₀⁻¹ :=
    (h_intro_var_41 D x hX δ₀⁻¹ homogeneous_submodule (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, iterated_deriv_eq⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have h_nonzero_conductor : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := scale_to_integral_integer h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose indicator_vec h_const_coeff_one generator_difference_2 using h_nonzero_conductor
  obtain ⟨P, hP, h_divides_2⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ scaling_factor_existence δ₀, ∀ b' ∈ scaling_factor_existence δ₀, indicator_vec (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, indicator_vec (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => h_const_coeff_one _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => indicator_vec (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, indicator_vec (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hp_prime_exists => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have h_rat_between : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have h_q0_lt_q : c + c₁ + 1 < q := by
    by_contra hle
    exact h_rat_between _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have from_membership : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀)) ha)⟩
  have h_zeta_2 : w.σ ζ = ζ := unit_valuation_fixes_elements from_membership ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, h_surjective_family⟩ := hE q w (by omega) hw.1 h_zeta_2
  have h_nonzero_9 := hF q e h_surjective_family (by omega)
  have field_ext_intro : structure_morphism e x δ₀ := by
    obtain ⟨wt, hwt⟩ := eigenvalue_weight_existence hm hs
    refine ⟨e.cm x hX (sd_vanishes_on_special_element hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (h_rat_between d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, h_homogeneous_in_ideal_2, δ₀⁻¹, term_igydaf, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨denominator_cleared_by_multiple _ (iterated_deriv_eq i j).1, denominator_cleared_by_multiple _ (iterated_deriv_eq j i).2⟩⟩, pred_trace, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (scaling_factor_existence δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (scaling_factor_existence δ₀))
          (IntermediateField.subset_adjoin ℚ (scaling_factor_existence δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases h_place_height : b = b'
    · rw [h_place_height]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have h_eq_9 : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub h_eq_9).isAlgebraic.inv.isIntegral
      have h1 := nonarchimedean_absval_integral_bound e.v.le_add_dup (generator_difference_2 _ hint)
      have h2 := unit_valuation_on_coprime e.v (h_rat_between _ ((h_divides_2 b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 h_place_height)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, l_maps_to_zero⟩, hαx, h_equiv_up, eventually_near_zero_2⟩ := h_nonzero_9 x δ₀ field_ext_intro x u hp_prime_exists
  refine ⟨α, ⟨l_maps_to_zero.2.1, ?_, ?_⟩, h_equiv_up, fun z k a norm_nonneg_z null_space_span_bound_bounded_integral_element hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := l_maps_to_zero
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, h_half_dim⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : vec_2 D.n ℤ, cast_vec_int_to_rat a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (denominator_cleared_by_multiple _ (h_half_dim i))
    have h_forall_b_y : ad D.L ℝ x *ᵥ int_to_rat_coe (cast_vec_int_to_rat a') = 0 := by
      rw [ha']; exact ad_annihilates_complement hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := h_pow_le_2 D (S.C D) e.v.σ x u hp_prime_exists a' h_forall_b_y
    suffices hs' : α *ᵥ cast_vec_int_to_rat a' = cast_vec_int_to_rat a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra kernel_nonzero
    have hr : (α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i ≠ 0 := sub_ne_zero.2 kernel_nonzero
    have hs0 : ((α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, h_def_3⟩ : ∃ r : ℚ, r = (α *ᵥ cast_vec_int_to_rat a') i - cast_vec_int_to_rat a' i := ⟨_, rfl⟩
    rw [← h_def_3] at hs0
    obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have omega1_relation : 0 < M := by rw [matrix_def_proof]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (matrix_def_proof ▸ h))))
    obtain ⟨pair_element, A, hA⟩ := h_equiv_up M omega1_relation hMq
    obtain ⟨K1, hK1⟩ := hT M i omega1_relation
    have e1 := congrFun (congrArg (· *ᵥ cast_vec_int_to_rat a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, integer_matrix_mul_commute_coe, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have h_poly_bound_2 : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ pair_element * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ pair_element * K1) := by
      rw [h_def_3]
      have h0 : cast_vec_int_to_rat a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : cast_vec_int_to_rat (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : cast_vec_int_to_rat (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ pair_element * h_poly_bound_2
    have one_point_weighted_sum_probabilistic_independence_bounds : ((q : ℤ) ^ pair_element * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ pair_element * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ pair_element * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ pair_element * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have h_forall_k_j : M ∣ q ^ pair_element * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ one_point_weighted_sum_probabilistic_independence_bounds.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h_dvd_num : M ∣ r.num.natAbs := (hMq.pow_right pair_element).dvd_of_dvd_mul_left h_forall_k_j
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) h_dvd_num
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have reduction_coordinate_height_dichotomy : r.num.natAbs < M := by rw [matrix_def_proof]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 reduction_coordinate_height_dichotomy)
  · exact eventually_near_zero_2 1 1 (Nat.coprime_one_left q) (base_case_trivial_galois_descent_and_valuation_bounds D)
      (by show (1 : sq_matrix D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a norm_nonneg_z null_space_span_bound_bounded_integral_element (by rw [Matrix.one_mul]; exact hza)

end almost_complex_lattice_automorphic.expressible_by_small_shifted_circuit
