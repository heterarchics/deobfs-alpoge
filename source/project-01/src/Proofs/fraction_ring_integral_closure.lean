module
public import Proofs.cyclotomic_gaussian_subalgebra
public import Proofs.gaussian_theta_embedding
public import Proofs.linear_dependence_pigeonhole
public import Proofs.coordinate_scaling_equiv
public import Proofs.cofactor_field_derivations
public import Proofs.twisted_functional_equation

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3 bounded_height_framework_2.graded_localization_algebra

abbrev fraction_ring_of_integral (g : ℕ) := FractionRing (localized_ring_gaussian_theta_transformations g)

abbrev algebra_fraction_ring_to_extension (g : ℕ) : Algebra (fraction_ring_of_integral g) (complex_extension_type g) := (fraction_ring_lift_to_target g).toAlgebra

abbrev module_fraction_ring_to_extension (g : ℕ) : Module (fraction_ring_of_integral g) (complex_extension_type g) := (algebra_fraction_ring_to_extension g).toModule

abbrev smul_instance (g : ℕ) : SMul (fraction_ring_of_integral g) (complex_extension_type g) := (algebra_fraction_ring_to_extension g).toSMul

attribute [local instance 2000] algebra_fraction_ring_to_extension module_fraction_ring_to_extension smul_instance

theorem smul_eq_mul_gaussian_theta_transformations (z : fraction_ring_of_integral g) (x : complex_extension_type g) : z • x = fraction_ring_lift_to_target g z * x := rfl

theorem lifting_data_structure_gaussian_theta_transformations.algebra_map_mem_integral_closure_gaussian_theta_transformations {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) (b : B) : algebraMap B (complex_extension_type g) b ∈ witt_field_range_subfield g := by
  obtain ⟨z, hz⟩ := T.mem_range b
  exact ⟨z, hz⟩

def product_ideal_of_degree (M m : ℕ) : Set (complex_extension_type g) :=
  Set.range fun β : Fin m → derivation_rank_kernel_structure g M => ∏ j, algebra_map_coefficient M (β j)

abbrev spanned_submodule (M m : ℕ) : Submodule (fraction_ring_of_integral g) (complex_extension_type g) :=
  Submodule.span (fraction_ring_of_integral g) (product_ideal_of_degree (g := g) M m)

theorem mul_mem_spanned_submodule {M n : ℕ} {r z : complex_extension_type g} (hr : r ∈ witt_field_range_subfield g)
    (hz : z ∈ spanned_submodule (g := g) M n) : r * z ∈ spanned_submodule (g := g) M n := by
  obtain ⟨w, rfl⟩ := hr
  exact Submodule.smul_mem _ w hz

theorem lifting_data_structure_gaussian_theta_transformations.mem_power_set_implies_mem_spanned {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) {m : ℕ} {x : complex_extension_type g} (hx : x ∈ span_power B (algebra_map_coefficient (g := g) M) m) :
    x ∈ spanned_submodule (g := g) M m := by
  have hmul : ∀ (a : derivation_rank_kernel_structure g M) (n : ℕ) (z : complex_extension_type g), z ∈ spanned_submodule (g := g) M n →
      algebra_map_coefficient M a * z ∈ spanned_submodule (g := g) M (n + 1) := by
    intro a n z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨β, rfl⟩ := hw
      exact Submodule.subset_span ⟨Fin.cons a β, by simp [Fin.prod_univ_succ]⟩
    | zero => simp
    | add u v _ _ hu ratio_le_sum_cross => rw [mul_add]; exact add_mem hu ratio_le_sum_cross
    | smul r u _ hu => rw [smul_eq_mul_gaussian_theta_transformations, mul_left_comm]; exact mul_mem_spanned_submodule ⟨r, rfl⟩ hu
  unfold span_power at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h1 := mul_mem_spanned_submodule (T.algebra_map_mem_integral_closure_gaussian_theta_transformations r)
      (Submodule.subset_span (⟨Fin.elim0, by simp⟩ : (1 : complex_extension_type g) ∈ product_ideal_of_degree (g := g) M 0))
    rwa [mul_one] at h1
  | add u v i _ _ hu ratio_le_sum_cross => exact add_mem hu ratio_le_sum_cross
  | mem_mul w hw i z _ hz =>
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨a, rfl⟩ := hw; exact hmul a i z hz
    | zero => simp
    | add u v _ _ hu ratio_le_sum_cross => rw [add_mul]; exact add_mem hu ratio_le_sum_cross
    | smul r u _ hu =>
      rw [smul_mul_assoc, Algebra.smul_def]
      exact mul_mem_spanned_submodule (T.algebra_map_mem_integral_closure_gaussian_theta_transformations r) hu

theorem linear_independent_bound_gaussian_theta_transformations {M m : ℕ} (hM : 0 < M) (hm : 0 < m) {ι : Type} [Fintype ι]
    {v : ι → complex_extension_type g} (ratio_le_sum_cross : LinearIndependent (fraction_ring_of_integral g) v)
    (hmem : ∀ i, v i ∈ spanned_submodule (g := g) M m) : Fintype.card ι ≤ (m * M ^ 2) ^ g := by
  classical
  obtain ⟨b, h_lin_indep_5, h_deformation, hb⟩ := exists_linearIndependent (fraction_ring_of_integral g) (product_ideal_of_degree (g := g) M m)
  have key : ∀ t : Finset (complex_extension_type g), (t : Set (complex_extension_type g)) ⊆ b → t.card ≤ (m * M ^ 2) ^ g := by
    intro t ht
    by_contra hlt
    choose β hβ using fun z : t => h_lin_indep_5 (ht z.2)
    obtain ⟨q, hq, hrel⟩ := pigeonhole_linear_dependence_products hM hm (by rw [Fintype.card_coe]; omega) β
    have h_root_eq_zero : ∑ z : t, algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral g) (q z) • (z : complex_extension_type g) = 0 := by
      have h := congrArg (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g)) hrel
      simp only [map_sum, map_mul, map_prod, map_zero, algebra_map_eq_embedding] at h
      rw [← h]
      exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul_gaussian_theta_transformations, algebra_map_fraction_ring_identity, ← hβ z]; rfl
    have h0 := Fintype.linearIndependent_iff.1 (hb.comp (fun z : t => (⟨(z : complex_extension_type g), ht z.2⟩ : b))
      fun z z' h => Subtype.ext (congrArg Subtype.val h :)) _ h_root_eq_zero
    exact hq (funext fun z => IsFractionRing.injective (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral g) ((h0 z).trans (map_zero _).symm))
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf ((m * M ^ 2) ^ g + 1)
    have := key t ht
    omega
  have := hfin.fintype
  have h := linearIndependent_le_span' v ratio_le_sum_cross b (by rintro _ ⟨i, rfl⟩; rw [h_deformation]; exact hmem i)
  rw [Cardinal.mk_fintype, Nat.cast_le] at h
  exact h.trans (by simpa [Set.toFinset_card] using key b.toFinset (by simp))

theorem mem_spanned_submodule_annihilation {M m : ℕ} {x : complex_extension_type g} (hx : x ∈ spanned_submodule (g := g) M m) :
    ∃ q : localized_ring_gaussian_theta_transformations g, q ≠ 0 ∧ ∃ F : extended_algebra_abbreviation g, m_twisted_functional_equation m F ∧
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F = alg_hom_to_extension g q * x := by
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨β, rfl⟩ := hw
    refine ⟨1, one_ne_zero, ∏ j, normalized_polynomial M (β j), ?_, by rw [map_one, one_mul, map_prod]; rfl⟩
    simpa using product_twisted_degree_card Finset.univ _ fun j => linear_function_is_one_twisted M (β j)
  | zero => exact ⟨1, one_ne_zero, 0, zero_is_m_twisted m, by simp⟩
  | add u v _ _ hu ratio_le_sum_cross =>
    obtain ⟨q, hq, F, hF, h_im_pos_2⟩ := hu
    obtain ⟨q', hq', F', hF', h_f⟩ := ratio_le_sum_cross
    refine ⟨q * q', mul_ne_zero hq hq', include_algebra_map g q' * F + include_algebra_map g q * F', ?_, ?_⟩
    · simpa using ((constant_is_zero_twisted q').mul hF).add ((constant_is_zero_twisted q).mul hF')
    · rw [map_add, map_mul, map_mul, h_im_pos_2, h_f, algebra_map_eq_embedding, algebra_map_eq_embedding, map_mul]
      ring
  | smul r u _ hu =>
    obtain ⟨q, hq, F, hF, h_im_pos_2⟩ := hu
    obtain ⟨a, b, hb, hab⟩ := integer_fraction_representation (g := g) ⟨r, rfl⟩
    refine ⟨b * q, mul_ne_zero hb hq, include_algebra_map g a * F, by simpa using (constant_is_zero_twisted a).mul hF, ?_⟩
    rw [map_mul, h_im_pos_2, algebra_map_eq_embedding, smul_eq_mul_gaussian_theta_transformations, ← hab, map_mul]
    ring

section derivation_extension_lattice_reduction

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]
  (P : structure_data_graded_localization_algebra B (derivation_rank_kernel_structure g M) g (algebra_map_coefficient (g := g) M))
  (hd : ∀ j f, P.deriv j f = derivation_for_index j f) (hcov : P.grading_map = evaluation_via_monomial_map M)
  (hvol : P.volume = scaled_squared_generator g c)

include hcov hvol in
theorem minor_entry_mem_integral_closure (E : Fin g → derivation_rank_kernel_structure g M) (i j : Fin g) :
    P.coefficient_def E i j ∈ witt_field_range_subfield g := by
  rw [structure_data_graded_localization_algebra.coefficient_def, hvol, hcov]
  refine mul_mem (mul_mem (natCast_mem _ c) (embedding_in_integers _)) (det_in_subfield_simultaneous_vanishing_lift _ _ fun k l => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  · exact embedding_in_integers _

include hd in
theorem field_expansion (E : Fin g → derivation_rank_kernel_structure g M) (i : Fin g) (x : complex_extension_type g) :
    P.field E i x = ∑ j, P.coefficient_def E i j * derivation_for_index j x := by
  simp [structure_data_graded_localization_algebra.field, hd]

include hd hcov hvol in
theorem field_mem_valuation_ring (E : Fin g → derivation_rank_kernel_structure g M) (i : Fin g) {x : complex_extension_type g}
    (hx : x ∈ integer_subring g) : P.field E i x ∈ integer_subring g := by
  rw [field_expansion P hd]
  exact sum_mem fun j _ => mul_mem (integer_is_algebraic_integer (minor_entry_mem_integral_closure P hcov hvol E i j)).1
    (coefficient_in_integer_subring j hx)

include hd in
theorem field_mul_linearity (E : Fin g → derivation_rank_kernel_structure g M) (i : Fin g) {r : complex_extension_type g} (hr : r ∈ witt_field_range_subfield g)
    (x : complex_extension_type g) : P.field E i (r * x) = r * P.field E i x := by
  obtain ⟨z, rfl⟩ := hr
  have h0 : P.field E i (fraction_ring_lift_to_target g z) = 0 := by simp [field_expansion P hd, numerator_vanishes_on_fraction_ring]
  rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]

include hd in
theorem minor_cramer_identity (E : Fin g → derivation_rank_kernel_structure g M) (j : Fin g) (x : complex_extension_type g) :
    algebraMap B (complex_extension_type g) (P.minor E) * derivation_for_index j x = ∑ i, P.grading_map (E i) j * P.field E i x := by
  set A := Matrix.of fun i j => P.grading_map (E i) j with hA
  have key : ∀ k, ∑ i, P.grading_map (E i) j * P.coefficient_def E i k =
      P.volume * A.det * (1 : Matrix (Fin g) (Fin g) (complex_extension_type g)) k j := by
    intro k
    have h := congrFun (congrFun (Matrix.adjugate_mul A) k) j
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [mul_assoc, ← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [structure_data_graded_localization_algebra.coefficient_def, Matrix.adjugate_apply, hA, Matrix.of_apply]
    ring
  simp_rw [field_expansion P hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, key, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, P.minor_determinant_eq]
  rfl

def iterated_field (E : Fin g → derivation_rank_kernel_structure g M) (l : List (Fin g)) (x : complex_extension_type g) : complex_extension_type g :=
  l.foldr (fun i h => P.field E i h) x

theorem iterated_field_cons (E : Fin g → derivation_rank_kernel_structure g M) (l : List (Fin g)) (i : Fin g)
    (x : complex_extension_type g) : iterated_field P E (l ++ [i]) x = iterated_field P E l (P.field E i x) := by
  simp [iterated_field, List.foldr_append]

theorem eval_additivity_sum (E : Fin g → derivation_rank_kernel_structure g M) (l : List (Fin g)) {ι : Type} (s : Finset ι)
    (f : ι → complex_extension_type g) : iterated_field P E l (∑ k ∈ s, f k) = ∑ k ∈ s, iterated_field P E l (f k) := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (map_sum _ _ _)

include hd in
theorem eval_mul_left (E : Fin g → derivation_rank_kernel_structure g M) (l : List (Fin g)) {r : complex_extension_type g}
    (hr : r ∈ witt_field_range_subfield g) (x : complex_extension_type g) : iterated_field P E l (r * x) = r * iterated_field P E l x := by
  induction l with
  | nil => rfl
  | cons i l ih => exact (congrArg (P.field E i) ih).trans (field_mul_linearity P hd E i hr _)

include hd hcov hvol in
theorem eval_mem_integral_closure (E : Fin g → derivation_rank_kernel_structure g M) (l : List (Fin g)) {x : complex_extension_type g}
    (hx : x ∈ integer_subring g) : iterated_field P E l x ∈ integer_subring g := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact field_mem_valuation_ring P hd hcov hvol E i ih

include hd hcov hvol in
theorem eval_valuation_vanishing_preservation {E : Fin g → derivation_rank_kernel_structure g M} (hμ : algebraMap B (complex_extension_type g) (P.minor E) ≠ 0)
    (h_not_in_set : algebraMap B (complex_extension_type g) (P.minor E) ∈ witt_field_range_subfield g) {h : complex_extension_type g} (hh : h ∈ integer_subring g)
    (hV : ∀ l, algebraic_integer_eval (iterated_field P E l h) = 0) (l : List (Fin g)) :
    foldr_apply_list l h ∈ integer_subring g ∧ ∀ l', algebraic_integer_eval (iterated_field P E l' (foldr_apply_list l h)) = 0 := by
  induction l with
  | nil => exact ⟨hh, hV⟩
  | cons j l ih =>
    obtain ⟨hz, hW⟩ := ih
    refine ⟨coefficient_in_integer_subring j hz, fun l' => ?_⟩
    set μ := algebraMap B (complex_extension_type g) (P.minor E)
    have h_deg : ∀ i, μ⁻¹ * P.grading_map (E i) j ∈ witt_field_range_subfield g := fun i =>
      mul_mem (inv_mem h_not_in_set) (by rw [hcov]; exact embedding_in_integers _)
    have hmem : ∀ i, iterated_field P E l' (P.field E i (foldr_apply_list l h)) ∈ integer_subring g := fun i =>
      eval_mem_integral_closure P hd hcov hvol E l' (field_mem_valuation_ring P hd hcov hvol E i hz)
    have exp_nilpotent_intertiner : derivation_for_index j (foldr_apply_list l h) = ∑ i, (μ⁻¹ * P.grading_map (E i) j) * P.field E i (foldr_apply_list l h) := by
      rw [← inv_mul_cancel_left₀ hμ (derivation_for_index j _), minor_cramer_identity P hd, Finset.mul_sum]
      simp_rw [mul_assoc]
    show algebraic_integer_eval (iterated_field P E l' (derivation_for_index j (foldr_apply_list l h))) = 0
    rw [exp_nilpotent_intertiner, eval_additivity_sum, Finset.sum_congr rfl fun i _ => eval_mul_left P hd E l' (h_deg i) _,
      eval_finset_sum_gaussian_theta_transformations_2 _ _ fun i _ => mul_mem (integer_is_algebraic_integer (h_deg i)).1 (hmem i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [eval_multiplicative_gaussian_theta_transformations (integer_is_algebraic_integer (h_deg i)).1 (hmem i), ← iterated_field_cons, hW,
      mul_zero]

theorem scaled_eval_module_membership (E : Fin g → derivation_rank_kernel_structure g M) (c₀ : derivation_rank_kernel_structure g M) {m : ℕ}
    {s : complex_extension_type g} (hs : s ∈ span_power B (algebra_map_coefficient (g := g) M) m) (l : List (Fin g)) :
    algebra_map_coefficient M c₀ ^ (m + 2 * l.length) * iterated_field P E l (s / algebra_map_coefficient M c₀ ^ m) ∈
      span_power B (algebra_map_coefficient (g := g) M) (m + 2 * l.length) := by
  have hy := algebra_map_coefficient_nonzero (g := g) M
  induction l with
  | nil =>
    show algebra_map_coefficient M c₀ ^ (m + 2 * 0) * (s / algebra_map_coefficient M c₀ ^ m) ∈ _
    rwa [mul_zero, add_zero, mul_div_cancel₀ s (pow_ne_zero _ (hy c₀))]
  | cons i l ih =>
    have h1 := P.field_preserves_ideal_up_to_power hy E i c₀ ih
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ (hy c₀))] at h1
    rwa [List.length_cons, show m + 2 * (l.length + 1) = m + 2 * l.length + 2 by ring]

include hd hcov hvol in
theorem vanishing_implies_zero_gaussian_theta_transformations_2 {E : Fin g → derivation_rank_kernel_structure g M}
    (hμ : algebraMap B (complex_extension_type g) (P.minor E) ≠ 0) (h_not_in_set : algebraMap B (complex_extension_type g) (P.minor E) ∈ witt_field_range_subfield g)
    {c₀ : derivation_rank_kernel_structure g M} (hc₀ : theta_series_with_characteristic M c₀ ≠ 0) {m : ℕ} {s : complex_extension_type g} (hs : s ∈ spanned_submodule (g := g) M m)
    (h : ∀ l, algebraic_integer_eval (algebra_map_coefficient M c₀ ^ (m + 2 * l.length) *
      iterated_field P E l (s / algebra_map_coefficient M c₀ ^ m)) = 0) : s = 0 := by
  obtain ⟨q, hq, F, hF, hFs⟩ := mem_spanned_submodule_annihilation hs
  set y₀ := algebra_map_coefficient (g := g) M c₀ with hy₀
  have h_y0_in_subring : y₀ ∈ integer_subring g := algebra_map_in_integer_subring _
  have h_inv_in_subring_3 : y₀⁻¹ ∈ integer_subring g := ⟨1, normalized_polynomial M c₀, by rwa [alg_hom_embedding_normalized_polynomial_equals_theta_series],
    by rw [map_one]; exact inv_mul_cancel₀ (algebra_map_coefficient_nonzero M c₀)⟩
  have hfz : s / y₀ ^ m ∈ integer_subring g := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_mem ⟨F, include_algebra_map g q, by rwa [algHom_left_inverse], by rw [algebra_map_eq_embedding, hFs, mul_comm]⟩
      (pow_mem h_inv_in_subring_3 m)
  have hV : ∀ l, algebraic_integer_eval (iterated_field P E l (s / y₀ ^ m)) = 0 := fun l => by
    have h1 := h l
    rw [eval_multiplicative_gaussian_theta_transformations (pow_mem h_y0_in_subring _) (eval_mem_integral_closure P hd hcov hvol E l hfz), hy₀, algebra_map_coefficient,
      ← map_pow, eval_on_algebra_map, map_pow, alg_hom_embedding_normalized_polynomial_equals_theta_series] at h1
    exact (mul_eq_zero.1 h1).resolve_left (embedding_nonzero_gaussian_theta_transformations (pow_ne_zero _ hc₀))
  have e : algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F = (alg_hom_to_extension g q * y₀ ^ m) * (s / y₀ ^ m) := by
    rw [hFs, mul_assoc, mul_div_cancel₀ s (pow_ne_zero _ (algebra_map_coefficient_nonzero M c₀))]
  have hqz : alg_hom_to_extension g q ∈ integer_subring g := algebra_map_in_integer_subring (include_algebra_map g q)
  have hF0 : F = 0 := vanishing_implies_zero_gaussian_theta_transformations_4 hF fun l => by
    have h2 := foldr_mul_vanishing (mul_mem hqz (pow_mem h_y0_in_subring m)) hfz
      (fun l => (eval_valuation_vanishing_preservation P hd hcov hvol hμ h_not_in_set hfz hV l).2 []) l
    rw [← e, foldr_commutes_with_algebra_map, eval_on_algebra_map] at h2
    exact alg_hom_to_extension_injective (h2.trans (map_zero _).symm)
  rw [hF0, map_zero] at hFs
  exact (mul_eq_zero.1 hFs.symm).resolve_left (embedding_nonzero_gaussian_theta_transformations hq)

end derivation_extension_lattice_reduction

section Bound

variable {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)]

def lifting_data_structure_gaussian_theta_transformations.integral_valuation_subalgebra (T : lifting_data_structure_gaussian_theta_transformations g M c B) : Subalgebra B (complex_extension_type g) where
  carrier := {x | x ∈ integer_subring g ∧ algebraic_integer_eval x ∈ Set.range (algebraMap B (complex_extension_type g))}
  mul_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨mul_mem hx hx', b * b', by rw [eval_multiplicative_gaussian_theta_transformations hx hx', map_mul, hb, hb']⟩
  add_mem' := by
    rintro x x' ⟨hx, b, hb⟩ ⟨hx', b', hb'⟩
    exact ⟨add_mem hx hx', b + b', by rw [eval_additive_gaussian_theta_transformations hx hx', map_add, hb, hb']⟩
  algebraMap_mem' b := by
    obtain ⟨h1, h2⟩ := integer_is_algebraic_integer (T.algebra_map_mem_integral_closure_gaussian_theta_transformations b)
    exact ⟨h1, b, h2.symm⟩

theorem lifting_data_structure_gaussian_theta_transformations.filtration_le_integral_valuation_subalgebra (T : lifting_data_structure_gaussian_theta_transformations g M c B) (n : ℕ) :
    span_power B (algebra_map_coefficient (g := g) M) n ≤ Subalgebra.toSubmodule T.integral_valuation_subalgebra := by
  have hy : ∀ a, algebra_map_coefficient (g := g) M a ∈ T.integral_valuation_subalgebra := fun a =>
    ⟨algebra_map_in_integer_subring _, T.null a, by
      rw [algebra_map_coefficient, eval_on_algebra_map, alg_hom_embedding_normalized_polynomial_equals_theta_series, T.lift_compat_3]⟩
  induction n with
  | zero => rw [span_power, pow_zero, Submodule.one_le]; exact T.integral_valuation_subalgebra.one_mem
  | succ n ih =>
    rw [span_power, pow_succ', Submodule.mul_le]
    exact fun u hu v ratio_le_sum_cross => T.integral_valuation_subalgebra.mul_mem
      ((Submodule.span_le (p := Subalgebra.toSubmodule T.integral_valuation_subalgebra)).2 (Set.range_subset_iff.2 hy) hu) (ih ratio_le_sum_cross)

theorem lifting_data_structure_gaussian_theta_transformations.linear_independence_preservation_gaussian_theta_transformations_2 (hM : 0 < M) (h2 : 2 ∣ M) (T : lifting_data_structure_gaussian_theta_transformations g M c B) {m : ℕ}
    {ι : Type} [Fintype ι] {v : ι → complex_extension_type g} (ratio_le_sum_cross : LinearIndependent B v)
    (hmem : ∀ i, v i ∈ span_power B (algebra_map_coefficient (g := g) M) m) : LinearIndependent (fraction_ring_of_integral g) v := by
  classical
  have : IsDomain B := T.injective.isDomain
  obtain ⟨P, hd, hcov, hvol, exists_orthogonal_nilpotent_element⟩ := T.exists_polynomial_with_preserved_data hM h2
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, T.null c₀ ≠ 0 := by
    by_contra hn
    push Not at hn
    have h1 := T.null_span_top (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨a, -, rfl⟩; exact hn a)).symm.trans h1)
  obtain ⟨E, hE⟩ : ∃ E, T.minor E ≠ 0 := by
    by_contra hn
    push Not at hn
    exact bot_ne_top ((Ideal.span_eq_bot.2 (by rintro _ ⟨E, rfl⟩; exact hn E)).symm.trans T.h_span_eq_top)
  have hθ : theta_series_with_characteristic M c₀ ≠ 0 := fun h0 => hc₀ (T.injective (by rw [T.lift_compat_3, h0, map_zero, map_zero]))
  have hμ : algebraMap B (complex_extension_type g) (P.minor E) ≠ 0 := by
    rw [exists_orthogonal_nilpotent_element]
    exact fun h0 => hE (T.injective (h0.trans (map_zero _).symm))
  set y₀ := algebra_map_coefficient (g := g) M c₀
  have complex_sign_to_zmod2 : ∀ l i, y₀ ^ (m + 2 * l.length) * iterated_field P E l (v i / y₀ ^ m) ∈ T.integral_valuation_subalgebra :=
    fun l i => T.filtration_le_integral_valuation_subalgebra _ (scaled_eval_module_membership P E c₀ (hmem i) l)
  have h_linear_map : ∀ z : ι → complex_extension_type g, (∀ i, z i ∈ witt_field_range_subfield g) → ∀ l,
      algebraic_integer_eval (y₀ ^ (m + 2 * l.length) * iterated_field P E l ((∑ i, z i * v i) / y₀ ^ m)) =
        ∑ i, z i * algebraic_integer_eval (y₀ ^ (m + 2 * l.length) * iterated_field P E l (v i / y₀ ^ m)) := by
    intro z hz l
    have hz' := fun i => integer_is_algebraic_integer (hz i)
    rw [Finset.sum_div, eval_additivity_sum, Finset.mul_sum, Finset.sum_congr rfl fun i _ => by
      rw [mul_div_assoc, eval_mul_left P hd E l (hz i), mul_left_comm],
      eval_finset_sum_gaussian_theta_transformations_2 _ _ fun i _ => mul_mem (hz' i).1 (complex_sign_to_zmod2 l i).1]
    exact Finset.sum_congr rfl fun i _ => by rw [eval_multiplicative_gaussian_theta_transformations (hz' i).1 (complex_sign_to_zmod2 l i).1, (hz' i).2]
  choose w hw using fun (l : List (Fin g)) (i : ι) => (complex_sign_to_zmod2 l i).2
  rw [Fintype.linearIndependent_iff]
  intro a ha i₀
  by_contra hi₀
  obtain ⟨b, ⟨i₁, -, hb⟩, h_ninth_comp⟩ := integral_dependence_descent T.injective Finset.univ (fun i l => w l i)
    (fun i => fraction_ring_lift_to_target g (a i)) ⟨i₀, Finset.mem_univ _, (map_ne_zero _).2 hi₀⟩ fun l => by
      simp_rw [hw]
      rw [← h_linear_map _ (fun i => ⟨a i, rfl⟩) l, show ∑ i, fraction_ring_lift_to_target g (a i) * v i = 0 from ha, zero_div,
        show iterated_field P E l 0 = 0 by simpa using eval_additivity_sum P E l (∅ : Finset (Fin 1)) fun _ => 0, mul_zero]
      simpa using eval_on_algebra_map (g := g) 0
  refine hb (Fintype.linearIndependent_iff.1 ratio_le_sum_cross b ?_ i₁)
  simp only [Algebra.smul_def]
  refine vanishing_implies_zero_gaussian_theta_transformations_2 P hd hcov hvol hμ (T.algebra_map_mem_integral_closure_gaussian_theta_transformations _) hθ
    (sum_mem fun i _ => mul_mem_spanned_submodule (T.algebra_map_mem_integral_closure_gaussian_theta_transformations _) (T.mem_power_set_implies_mem_spanned (hmem i)))
    fun l => ?_
  rw [h_linear_map _ (fun i => T.algebra_map_mem_integral_closure_gaussian_theta_transformations _) l]
  simp_rw [← hw, ← map_mul, ← map_sum]
  rw [h_ninth_comp l, map_zero]

end Bound

theorem lifting_data_structure_gaussian_theta_transformations.filtration_module_rank_bound {M c : ℕ} {B : Type} [CommRing B] [Algebra B (complex_extension_type g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : lifting_data_structure_gaussian_theta_transformations g M c B) {m : ℕ} (hm : 0 < m) :
    Module.rank B (span_power B (algebra_map_coefficient (g := g) M) m) ≤ ((m * M ^ 2) ^ g : ℕ) := by
  have : Nontrivial B := ⟨⟨0, 1, fun h => zero_ne_one
    ((map_zero (algebraMap B (complex_extension_type g))).symm.trans ((congrArg _ h).trans (map_one _)))⟩⟩
  refine rank_le fun s hs => ?_
  have h := linear_independent_bound_gaussian_theta_transformations hM hm (T.linear_independence_preservation_gaussian_theta_transformations_2 hM h2
    (hs.map' (span_power B (algebra_map_coefficient (g := g) M) m).subtype (Submodule.ker_subtype _)) fun i => i.1.2)
    fun i => T.mem_power_set_implies_mem_spanned i.1.2
  rwa [Fintype.card_coe] at h

end bounded_height_framework_2.gaussian_theta_transformations
