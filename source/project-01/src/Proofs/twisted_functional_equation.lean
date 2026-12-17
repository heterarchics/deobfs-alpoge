module
public import Proofs.complex_extension_inject
public import Proofs.gaussian_theta_embedding

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def m_twisted_functional_equation (m : ℕ) (F : extended_algebra_abbreviation g) : Prop :=
  ∀ x x' : opens_sigma_g g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
    x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x'

theorem m_twisted_functional_equation.add {m : ℕ} {F G : extended_algebra_abbreviation g} (hF : m_twisted_functional_equation m F)
    (hG : m_twisted_functional_equation m G) : m_twisted_functional_equation m (F + G) := fun x x' h => by
  show _ * (F.1 x + G.1 x) = _ * (F.1 x' + G.1 x')
  rw [mul_add, mul_add, hF x x' h, hG x x' h]

theorem m_twisted_functional_equation.mul {m n : ℕ} {F G : extended_algebra_abbreviation g} (hF : m_twisted_functional_equation m F)
    (hG : m_twisted_functional_equation n G) : m_twisted_functional_equation (m + n) (F * G) := fun x x' h => by
  show _ * (F.1 x * G.1 x) = _ * (F.1 x' * G.1 x')
  linear_combination (x'.1 (.inr none) ^ n * G.1 x) * hF x x' h + (x.1 (.inr none) ^ m * F.1 x') * hG x x' h

theorem zero_is_m_twisted (m : ℕ) : m_twisted_functional_equation m (0 : extended_algebra_abbreviation g) := fun x x' _ => by
  show _ * 0 = _ * 0
  simp

theorem constant_is_zero_twisted (F : localized_ring_gaussian_theta_transformations g) : m_twisted_functional_equation 0 (include_algebra_map g F) := by
  intro x x' h
  have e : (⟨fun s => x.1 (.inl s), x.2⟩ : invertible_matrix_opens g) = ⟨fun s => x'.1 (.inl s), x'.2⟩ :=
    Subtype.ext (funext fun s => h (.inl s) (by simp))
  show _ * F.1 ⟨fun s => x.1 (.inl s), x.2⟩ = _ * F.1 ⟨fun s => x'.1 (.inl s), x'.2⟩
  rw [e, pow_zero, pow_zero]

theorem linear_function_is_one_twisted (M : ℕ) (c : derivation_rank_kernel_structure g M) :
    m_twisted_functional_equation 1 (normalized_polynomial (g := g) M c) := by
  intro x x' h
  have e1 : (fun t => x.1 (.inl t)) = fun t => x'.1 (.inl t) := funext fun t => h _ (by simp)
  have e2 : (fun j => x.1 (.inr (some j))) = fun j => x'.1 (.inr (some j)) := funext fun j => h _ (by simp)
  show x'.1 (.inr none) ^ 1 * (x.1 (.inr none) * rational_point_lattice_term 0 M (matrix_from_extended_function fun t => x.1 (.inl t))
      ((1 : ℂ) • fun j => x.1 (.inr (some j))) c) = x.1 (.inr none) ^ 1 * (x'.1 (.inr none) *
      rational_point_lattice_term 0 M (matrix_from_extended_function fun t => x'.1 (.inl t)) ((1 : ℂ) • fun j => x'.1 (.inr (some j))) c)
  rw [e1, e2]
  ring

theorem product_twisted_degree_card {ι : Type} (s : Finset ι) (f : ι → extended_algebra_abbreviation g)
    (hf : ∀ i, m_twisted_functional_equation 1 (f i)) : m_twisted_functional_equation s.card (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant_is_zero_twisted (g := g) 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a).mul ih

abbrev witt_field_range_subfield (g : ℕ) : Subfield (complex_extension_type g) := (fraction_ring_lift_to_target g).fieldRange

theorem algebra_map_fraction_ring_identity (F : localized_ring_gaussian_theta_transformations g) :
    fraction_ring_lift_to_target g (algebraMap (localized_ring_gaussian_theta_transformations g) (FractionRing (localized_ring_gaussian_theta_transformations g)) F) = alg_hom_to_extension g F :=
  IsFractionRing.lift_algebraMap (g := (alg_hom_to_extension g).toRingHom) alg_hom_to_extension_injective F

theorem algebra_map_eq_embedding (F : localized_ring_gaussian_theta_transformations g) :
    algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (include_algebra_map g F) = alg_hom_to_extension g F := rfl

theorem embedding_in_integers (F : localized_ring_gaussian_theta_transformations g) : alg_hom_to_extension g F ∈ witt_field_range_subfield g :=
  ⟨_, algebra_map_fraction_ring_identity F⟩

theorem embedding_nonzero_gaussian_theta_transformations {F : localized_ring_gaussian_theta_transformations g} (hF : F ≠ 0) : alg_hom_to_extension g F ≠ 0 := fun h =>
  hF (alg_hom_to_extension_injective (h.trans (map_zero (alg_hom_to_extension g)).symm))

theorem integer_fraction_representation {r : complex_extension_type g} (hr : r ∈ witt_field_range_subfield g) :
    ∃ a b : localized_ring_gaussian_theta_transformations g, b ≠ 0 ∧ r * alg_hom_to_extension g b = alg_hom_to_extension g a := by
  obtain ⟨z, rfl⟩ := hr
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := localized_ring_gaussian_theta_transformations g) z
  refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [map_div₀, algebra_map_fraction_ring_identity, algebra_map_fraction_ring_identity,
    div_mul_cancel₀ (alg_hom_to_extension g a) (embedding_nonzero_gaussian_theta_transformations (nonZeroDivisors.ne_zero hb))]

def is_algebraic_integer (x : complex_extension_type g) : Prop :=
  ∃ F t : extended_algebra_abbreviation g, algHom_embedding g t ≠ 0 ∧
    x * algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) t = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F

def integer_subring (g : ℕ) : Subring (complex_extension_type g) where
  carrier := {x | is_algebraic_integer x}
  mul_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * F', t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_mul, map_mul, ← h, ← h']
    ring
  one_mem' := ⟨1, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  add_mem' := by
    rintro x x' ⟨F, t, ht, h⟩ ⟨F', t', ht', h'⟩
    refine ⟨F * t' + F' * t, t * t', by rw [map_mul]; exact mul_ne_zero ht ht', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by rw [map_one]; exact one_ne_zero, by simp⟩
  neg_mem' := by
    rintro x ⟨F, t, ht, h⟩
    exact ⟨-F, t, ht, by rw [map_neg, ← h]; ring⟩

open Classical in
def algebraic_integer_eval (x : complex_extension_type g) : complex_extension_type g :=
  if h : is_algebraic_integer x then
    alg_hom_to_extension g (algHom_embedding g h.choose) / alg_hom_to_extension g (algHom_embedding g h.choose_spec.choose)
  else 0

theorem algebraic_integer_eval_well_defined {x : complex_extension_type g} {F t F' t' : extended_algebra_abbreviation g} (ht : algHom_embedding g t ≠ 0)
    (ht' : algHom_embedding g t' ≠ 0)
    (h : x * algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) t = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F)
    (h' : x * algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) t' = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F') :
    alg_hom_to_extension g (algHom_embedding g F) / alg_hom_to_extension g (algHom_embedding g t) =
      alg_hom_to_extension g (algHom_embedding g F') / alg_hom_to_extension g (algHom_embedding g t') := by
  rw [div_eq_div_iff (embedding_nonzero_gaussian_theta_transformations (g := g) ht) (embedding_nonzero_gaussian_theta_transformations (g := g) ht')]
  have key : F * t' = F' * t := by
    apply IsFractionRing.injective (extended_algebra_abbreviation g) (complex_extension_type g)
    rw [map_mul, map_mul, ← h, ← h']
    ring
  simpa only [map_mul] using congrArg (fun u => alg_hom_to_extension g (algHom_embedding g u)) key

theorem algebraic_integer_eval_formula {x : complex_extension_type g} {F t : extended_algebra_abbreviation g} (ht : algHom_embedding g t ≠ 0)
    (h : x * algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) t = algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F) :
    algebraic_integer_eval x = alg_hom_to_extension g (algHom_embedding g F) / alg_hom_to_extension g (algHom_embedding g t) := by
  have hx : is_algebraic_integer x := ⟨F, t, ht, h⟩
  rw [algebraic_integer_eval, dite_eq_left hx]
  exact algebraic_integer_eval_well_defined hx.choose_spec.choose_spec.1 ht hx.choose_spec.choose_spec.2 h

theorem algebra_map_in_integer_subring (F : extended_algebra_abbreviation g) : algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F ∈ integer_subring g :=
  ⟨F, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem eval_on_algebra_map (F : extended_algebra_abbreviation g) :
    algebraic_integer_eval (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F) = alg_hom_to_extension g (algHom_embedding g F) := by
  rw [algebraic_integer_eval_formula (F := F) (t := 1) (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]), map_one,
    map_one, div_one]

theorem eval_additive_gaussian_theta_transformations {x x' : complex_extension_type g} (hx : x ∈ integer_subring g) (hx' : x' ∈ integer_subring g) :
    algebraic_integer_eval (x + x') = algebraic_integer_eval x + algebraic_integer_eval x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [algebraic_integer_eval_formula ht h, algebraic_integer_eval_formula ht' h', algebraic_integer_eval_formula (F := F * t' + F' * t)
    (by rw [map_mul]; exact mul_ne_zero ht ht') (by rw [map_add, map_mul, map_mul, map_mul, ← h, ← h']; ring)]
  have h1 := embedding_nonzero_gaussian_theta_transformations ht
  have h2 := embedding_nonzero_gaussian_theta_transformations ht'
  simp only [map_add, map_mul]
  field_simp

theorem eval_multiplicative_gaussian_theta_transformations {x x' : complex_extension_type g} (hx : x ∈ integer_subring g) (hx' : x' ∈ integer_subring g) :
    algebraic_integer_eval (x * x') = algebraic_integer_eval x * algebraic_integer_eval x' := by
  obtain ⟨F, t, ht, h⟩ := hx
  obtain ⟨F', t', ht', h'⟩ := hx'
  rw [algebraic_integer_eval_formula ht h, algebraic_integer_eval_formula ht' h', algebraic_integer_eval_formula (F := F * F') (by rw [map_mul]; exact mul_ne_zero ht ht')
    (by rw [map_mul, map_mul, ← h, ← h']; ring), map_mul, map_mul, map_mul, map_mul, mul_div_mul_comm]

theorem eval_finset_sum_gaussian_theta_transformations_2 {ι : Type} (s : Finset ι) (f : ι → complex_extension_type g) (hf : ∀ i ∈ s, f i ∈ integer_subring g) :
    algebraic_integer_eval (∑ i ∈ s, f i) = ∑ i ∈ s, algebraic_integer_eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using eval_on_algebra_map (g := g) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eval_additive_gaussian_theta_transformations (hf a (Finset.mem_insert_self a s))
      (sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem integer_is_algebraic_integer {r : complex_extension_type g} (hr : r ∈ witt_field_range_subfield g) :
    r ∈ integer_subring g ∧ algebraic_integer_eval r = r := by
  obtain ⟨a, b, hb, hab⟩ := integer_fraction_representation hr
  have hb' : algHom_embedding g (include_algebra_map g b) ≠ 0 := by rwa [algHom_left_inverse]
  refine ⟨⟨include_algebra_map g a, include_algebra_map g b, hb', hab⟩, ?_⟩
  rw [algebraic_integer_eval_formula (F := include_algebra_map g a) hb' hab, algHom_left_inverse, algHom_left_inverse, ← hab,
    mul_div_cancel_right₀ r (embedding_nonzero_gaussian_theta_transformations hb)]

theorem coefficient_in_integer_subring (j : Fin g) {x : complex_extension_type g} (hx : x ∈ integer_subring g) :
    derivation_for_index j x ∈ integer_subring g := by
  obtain ⟨F, t, ht, h⟩ := hx
  refine ⟨t * derivation_j j F - F * derivation_j j t, t * t, by rw [map_mul]; exact mul_ne_zero ht ht, ?_⟩
  have hd := congrArg (derivation_for_index j) h
  simp only [Derivation.leibniz, derivation_vanishes_on_algebra_image, smul_eq_mul] at hd
  rw [map_sub, map_mul, map_mul, map_mul, ← h]
  linear_combination (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) t) * hd

theorem det_in_subfield_simultaneous_vanishing_lift {K : Type} [Field K] (S : Subfield K) {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hA _ _) _

def foldr_apply_list (l : List (Fin g)) (x : complex_extension_type g) : complex_extension_type g :=
  l.foldr (fun j h => derivation_for_index j h) x

theorem foldr_append_cons (l : List (Fin g)) (j : Fin g) (x : complex_extension_type g) :
    foldr_apply_list (l ++ [j]) x = foldr_apply_list l (derivation_for_index j x) := by
  simp [foldr_apply_list, List.foldr_append]

theorem foldr_additive (l : List (Fin g)) (x x' : complex_extension_type g) :
    foldr_apply_list l (x + x') = foldr_apply_list l x + foldr_apply_list l x' := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivation_for_index j) ih).trans (map_add _ _ _)

theorem foldr_commutes_with_algebra_map (l : List (Fin g)) (F : extended_algebra_abbreviation g) :
    foldr_apply_list l (algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) F) =
      algebraMap (extended_algebra_abbreviation g) (complex_extension_type g) (l.foldr (fun j G => derivation_j j G) F) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact (congrArg (derivation_for_index j) ih).trans (derivation_vanishes_on_algebra_image _ _)

theorem foldr_preserves_integer_subring (l : List (Fin g)) {x : complex_extension_type g} (hx : x ∈ integer_subring g) :
    foldr_apply_list l x ∈ integer_subring g := by
  induction l with
  | nil => exact hx
  | cons j l ih => exact coefficient_in_integer_subring j ih

theorem foldr_mul_vanishing {a h : complex_extension_type g} (ha : a ∈ integer_subring g) (hh : h ∈ integer_subring g)
    (left_kernel_of_one_minus_eps : ∀ l, algebraic_integer_eval (foldr_apply_list l h) = 0) (l : List (Fin g)) : algebraic_integer_eval (foldr_apply_list l (a * h)) = 0 := by
  induction l using List.reverseRecOn generalizing a h with
  | nil => exact (eval_multiplicative_gaussian_theta_transformations ha hh).trans (by rw [show algebraic_integer_eval h = 0 from left_kernel_of_one_minus_eps [], mul_zero])
  | append_singleton l j ih =>
    have h_is_unit_diff := coefficient_in_integer_subring j hh
    have hda := coefficient_in_integer_subring j ha
    rw [foldr_append_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, foldr_additive,
      eval_additive_gaussian_theta_transformations (foldr_preserves_integer_subring l (mul_mem ha h_is_unit_diff)) (foldr_preserves_integer_subring l (mul_mem hh hda)),
      ih ha h_is_unit_diff (fun l' => by rw [← foldr_append_cons]; exact left_kernel_of_one_minus_eps _), mul_comm h, ih hda hh left_kernel_of_one_minus_eps, add_zero]

theorem integral_dependence_descent {A L ι Λ : Type} [CommRing A] [IsDomain A] [Field L] [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) [DecidableEq ι] (s : Finset ι) (w : ι → Λ → A) (c : ι → L)
    (hc : ∃ i ∈ s, c i ≠ 0) (h : ∀ p, ∑ i ∈ s, c i * algebraMap A L (w i p) = 0) :
    ∃ b : ι → A, (∃ i ∈ s, b i ≠ 0) ∧ ∀ p, ∑ i ∈ s, b i * w i p = 0 := by
  induction s using Finset.induction_on generalizing w c with
  | empty => simp at hc
  | insert j s hj ih =>
    have kernel_nonzero : ∀ i ∈ s, i ≠ j := fun i hi => ne_of_mem_of_not_mem hi hj
    by_cases hw : ∀ p, w j p = 0
    · refine ⟨Pi.single j 1, ⟨j, Finset.mem_insert_self j s, by simp⟩, fun p => ?_⟩
      rw [Finset.sum_insert hj, hw p, mul_zero, zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [Pi.single_eq_of_ne (kernel_nonzero i hi), zero_mul]
    push Not at hw
    obtain ⟨p₀, ha⟩ := hw
    by_cases hcs : ∃ i ∈ s, c i ≠ 0
    · obtain ⟨b', ⟨i₀, hi₀, hb'⟩, hrel⟩ := ih (fun i p => w j p₀ * w i p - w j p * w i p₀) c hcs fun p => by
        have e1 := h p
        have e0 := h p₀
        rw [Finset.sum_insert hj] at e1 e0
        simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm (c _), ← Finset.mul_sum]
        linear_combination (algebraMap A L (w j p₀)) * e1 - (algebraMap A L (w j p)) * e0
      refine ⟨fun i => if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i,
        ⟨i₀, Finset.mem_insert_of_mem hi₀, by simp only [ite_eq_right (kernel_nonzero i₀ hi₀)]; exact mul_ne_zero ha hb'⟩, fun p => ?_⟩
      have e := hrel p
      simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm (b' _), ← Finset.mul_sum] at e
      have main_theorem_chain_2_main_implication_chains : ∑ i ∈ s, (if i = j then -∑ k ∈ s, b' k * w k p₀ else w j p₀ * b' i) * w i p =
          w j p₀ * ∑ i ∈ s, b' i * w i p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (kernel_nonzero i hi), mul_assoc]
      dsimp only
      rw [Finset.sum_insert hj, ite_eq_left rfl, main_theorem_chain_2_main_implication_chains]
      linear_combination e
    · push Not at hcs
      obtain ⟨i, hi, hci⟩ := hc
      obtain rfl : i = j := (Finset.mem_insert.1 hi).resolve_right fun h' => hci (hcs i h')
      have e0 := h p₀
      rw [Finset.sum_insert hj, Finset.sum_eq_zero fun k hk => by rw [hcs k hk, zero_mul], add_zero] at e0
      exact absurd e0 (mul_ne_zero hci fun h0 => ha (hA (h0.trans (map_zero _).symm)))


end bounded_height_framework_2.gaussian_theta_transformations
