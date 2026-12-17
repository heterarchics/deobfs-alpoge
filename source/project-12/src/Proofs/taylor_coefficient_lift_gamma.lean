import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace taylor_coefficient_lift

def representation_with_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : valuation_family_structure D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, good_sequence_properties c a ρ → cone_module_product_expansion (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (stabilized_up_to_n c a → cone_module_product_expansion (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, stabilized_up_to_n c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def c_vertex_element {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), representation_with_bound (A.H s.1).tovaluation_family_structure s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def lift_taylor_coefficient {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (c_vertex_element A s).1 (c_vertex_element A s).2.1 (c_vertex_element A s).2.2 ((A.H s.1).δ s.2)

theorem taylor_coefficients_satisfy_condition_p2 (hS : prime_two_valuation_decomposition) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : full_covering_structure l D) (hA : A.approximation_conditions_one_point_action_gl_transform) (s : A.I × PadicAlgCl p) (hs : stabilized_up_to_n (A.c s.1) s.2 ∨ s.2 = 0) :
    representation_with_bound (A.H s.1).tovaluation_family_structure s.2 (c_vertex_element A s).1 (c_vertex_element A s).2.1 (c_vertex_element A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), representation_with_bound (A.H s.1).tovaluation_family_structure s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, h_good_regime, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).tovaluation_family_structure he h_good_regime hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold c_vertex_element
  rw [dif_pos hex]
  exact hex.choose_spec

theorem leading_term_of_lex_element (r : ℝ) (s : ℤ) :
    log_cubed_bound (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold log_cubed_bound
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem trailing_term_of_lex_element (r : ℝ) (s : ℤ) :
    valuation_int_part (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold valuation_int_part
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem gamma_surjective_from_lex_taylor_coefficient_lift (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem gamma_one_is_lex_zero_taylor_coefficient_lift :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem gamma_arithmetic_properties (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    log_cubed_bound (γ * δ) = log_cubed_bound γ + log_cubed_bound δ ∧ valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ ∧ log_cubed_bound γ⁻¹ = -log_cubed_bound γ ∧ valuation_int_part γ⁻¹ = -valuation_int_part γ ∧
    (γ ≤ δ ↔ log_cubed_bound γ < log_cubed_bound δ ∨ (log_cubed_bound γ = log_cubed_bound δ ∧ valuation_int_part δ ≤ valuation_int_part γ)) ∧
    (log_cubed_bound γ = log_cubed_bound δ → valuation_int_part γ = valuation_int_part δ → γ = δ) ∧ log_cubed_bound 1 = 0 ∧ valuation_int_part 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := gamma_surjective_from_lex_taylor_coefficient_lift γ hγ
  obtain ⟨b, n, rfl⟩ := gamma_surjective_from_lex_taylor_coefficient_lift δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, leading_term_of_lex_element, leading_term_of_lex_element, leading_term_of_lex_element]
  · rw [hmul, trailing_term_of_lex_element, trailing_term_of_lex_element, trailing_term_of_lex_element]
    ring
  · rw [hinv, leading_term_of_lex_element, leading_term_of_lex_element]
  · rw [hinv, trailing_term_of_lex_element, trailing_term_of_lex_element]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, leading_term_of_lex_element,
      leading_term_of_lex_element, trailing_term_of_lex_element, trailing_term_of_lex_element]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [leading_term_of_lex_element, leading_term_of_lex_element, trailing_term_of_lex_element, trailing_term_of_lex_element]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [gamma_one_is_lex_zero_taylor_coefficient_lift, leading_term_of_lex_element]
  · rw [gamma_one_is_lex_zero_taylor_coefficient_lift, trailing_term_of_lex_element]
    simp

theorem weight_monotone_and_p_small {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.base_valuation x ≤ S.base_valuation y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.base_valuation x ≠ 0 := (S.base_valuation).ne_zero_iff.2 hx
    have hy0 : S.base_valuation y ≠ 0 := (S.base_valuation).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have h_directed : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := gamma_arithmetic_properties _ _ hxd h_directed
    obtain ⟨-, -, -, -, h_height_bound_9, h_gamma_prop, -, -⟩ := gamma_arithmetic_properties _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact h_height_bound_9.2 (Or.inl h)
    · exact (h_gamma_prop h ((S.valuation_int_zero x).trans (S.valuation_int_zero y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.base_valuation (p : F) ≠ 0 := (S.base_valuation).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, one_le_I1⟩ := gamma_arithmetic_properties 1 (S.base_valuation (p : F)) one_ne_zero h0
    have hlg : log_cubed_bound (S.base_valuation (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, one_le_I1, S.valuation_int_zero]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, h_coeff_eq_9, -⟩ := gamma_arithmetic_properties 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', h_coeff_eq_9, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem nonempty_dir_preserved {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : embedding_data_embedding_scheme_construction A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem lift_weight_bound_p_equals_2 {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : commutes_with_binary_op) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : valuation_family_structure D z c) (A B C : F → F) (hd : representation_with_bound H a A B C)
    (hodd : Odd (valuation_int_part (S.w d (z - algebraMap _ F a))))
    (ball_bounded_prop : ∀ g h, (∀ ρ, good_sequence_properties c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    q_add_mul_structure (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (weight_monotone_and_p_small S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨ball_bounded_prop _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, ball_bounded_prop _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    ball_bounded_prop _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem le_iff_val_and_angular {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ log_cubed_bound a < log_cubed_bound b ∨ (log_cubed_bound a = log_cubed_bound b ∧ valuation_int_part b ≤ valuation_int_part a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem one_val_angular_zero : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  constructor <;> simp [log_cubed_bound, valuation_int_part] <;> rfl

theorem val_zero_angular_nonneg_implies_le_one {a : Γ} (h0 : log_cubed_bound a = 0) (h1 : 0 ≤ valuation_int_part a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (le_iff_val_and_angular ha one_ne_zero).2
      (.inr ⟨by rw [h0, one_val_angular_zero.1], by rw [one_val_angular_zero.2]; exact h1⟩)

theorem val_angular_zero_implies_eq_one {a : Γ} (ha : a ≠ 0) (h0 : log_cubed_bound a = 0) (h1 : valuation_int_part a = 0) : a = 1 :=
  le_antisymm (val_zero_angular_nonneg_implies_le_one h0 h1.ge)
    ((le_iff_val_and_angular one_ne_zero ha).2 (.inr ⟨by rw [h0, one_val_angular_zero.1],
      by rw [one_val_angular_zero.2, h1]⟩))

theorem valuation_trivial_on_base_field_taylor_coefficient_lift {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  val_angular_zero_implies_eq_one ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem valuation_le_one_on_base_field_taylor_coefficient_lift {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_trivial_on_base_field_taylor_coefficient_lift hu hc).le


theorem lift_satisfies_base_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (hfl : derivation_kernel_condition D) (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : representation_with_bound (A.H s.1).tovaluation_family_structure s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (h_generic : A.is_valuation_derivation_framework_2 base s (S.w d)) :
    subalgebra_stability_property S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := h_generic
  have intertwining_structured_decomposition_partition_3 : ∀ b ∈ P, theory_with_continuous_lub (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => valuation_le_one_on_base_field_taylor_coefficient_lift (intertwining_structured_decomposition_partition_3 b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have h_iterated_derivations : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).rational_linear_map_integrality s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have mul_bound : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have h_inv_two_in_r : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, valuation_trivial_on_base_field_taylor_coefficient_lift (intertwining_structured_decomposition_partition_3 b hb) two_ne_zero, inv_one]
  have log_bound_3 : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (valuation_le_one_on_base_field_taylor_coefficient_lift (intertwining_structured_decomposition_partition_3 b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact val_zero_angular_nonneg_implies_le_one (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [val_angular_zero_implies_eq_one ((Valuation.ne_zero_iff _).2 h0) ((intertwining_structured_decomposition_partition_3 b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        val_angular_zero_implies_eq_one ((Valuation.ne_zero_iff _).2 h0) ((intertwining_structured_decomposition_partition_3 b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (intertwining_structured_decomposition_partition_3 b hb) g (hg b hb), h_iterated_derivations g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) log_bound_3) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ h_inv_two_in_r) hC) (h_iterated_derivations _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (h_iterated_derivations _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem mul_bound hA) (h_iterated_derivations _ hA)
  · exact mul_mem (mul_mem (mul_mem mul_bound log_bound_3) hB) (h_iterated_derivations _ hB)
  · exact mul_mem (pow_mem hB 2) (h_iterated_derivations _ log_bound_3)

theorem valuation_order_via_angular {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, log_cubed_bound (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ valuation_int_part (u h) ≤ valuation_int_part (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(gamma_arithmetic_properties (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem valuation_le_one_via_angular {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, log_cubed_bound (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ valuation_int_part (u g) := by
  have h1 := valuation_order_via_angular u hu hg one_ne_zero
  rwa [map_one, (gamma_arithmetic_properties 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem angular_component_pow_nat {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : valuation_int_part (γ ^ k) = k * valuation_int_part γ := by
  induction k with
  | zero => simpa using (gamma_arithmetic_properties 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (gamma_arithmetic_properties _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem angular_component_pow_int {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  cases n with
  | ofNat k => simpa using angular_component_pow_nat hγ k
  | negSucc k =>
    rw [zpow_negSucc, (gamma_arithmetic_properties _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, angular_component_pow_nat hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem lift_satisfies_extended_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (hfl : derivation_kernel_condition D) (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : representation_with_bound (A.H s.1).tovaluation_family_structure s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (prefix_filter_set : Set F) (multi_index_state_construction : A.valuation_admissibility_condition prefix_filter_set s (S.w d)) :
    valuation_admissibility_condition S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) prefix_filter_set d
      ((A.H s.1).u s.2) := by
  have opaque_X_property_from_group_data : stabilized_up_to_n (A.c s.1) s.2 := multi_index_state_construction.1
  obtain ⟨intertwining_structured_decomposition_partition_3, hπ⟩ := (A.H s.1).place s.2 opaque_X_property_from_group_data
  have hlg : ∀ g, log_cubed_bound ((A.H s.1).u s.2 g) = 0 := intertwining_structured_decomposition_partition_3.1
  have pi_ne_zero_2 : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [valuation_int_part] at hπ
  have kernel_nonzero_3 : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have h_level_bound : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (valuation_le_one_via_angular _ hlg pi_ne_zero_2).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have h_9 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
      rw [h_9]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := gamma_arithmetic_properties 1 1 one_ne_zero one_ne_zero
    refine (gamma_arithmetic_properties _ _ (kernel_nonzero_3 _ h_pow_le_pow_6) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, h_9]
      exact intertwining_structured_decomposition_partition_3.2 2
  unfold valuation_admissibility_condition
  refine ⟨intertwining_structured_decomposition_partition_3, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g h_valuation_bound_7
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_valuation_bound_7 (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ intertwining_structured_decomposition_partition_3 x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (valuation_le_one_via_angular _ hlg h_valuation_bound_7).1 (hreg g ((valuation_le_one_via_angular _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with pi_def_eq
      set n := valuation_int_part (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ pi_ne_zero_2)
      have h_val_lt_one : u π ≠ 0 := kernel_nonzero_3 _ pi_ne_zero_2
      have h_basis_2 : valuation_int_part (u e) = 0 := by
        rw [he, map_mul, (gamma_arithmetic_properties _ _ (kernel_nonzero_3 _ hg) (kernel_nonzero_3 _ (zpow_ne_zero _ pi_ne_zero_2))).2.1, map_zpow₀,
          angular_component_pow_int h_val_lt_one, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (valuation_le_one_via_angular _ hlg he0).2 h_basis_2.ge
      have independent_on_Z : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ pi_ne_zero_2, neg_add_cancel, zpow_zero, mul_one]
      have h_deriv_expansion : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [independent_on_Z]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases quadratic_form_real_part_nonnegativity : (n : F) = 0
        · rw [quadratic_form_real_part_nonnegativity, map_zero]
          exact zero_le
        · refine (valuation_le_one_via_angular _ hlg quadratic_form_real_part_nonnegativity).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (intertwining_structured_decomposition_partition_3.2 _).ge
      have h_val_bound_9 : u (D π) ≤ 1 := hreg π h_level_bound
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ pi_ne_zero_2, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [h_deriv_expansion]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_level_bound
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' h_val_bound_9
      have specialized_chart_implication := (valuation_order_via_angular _ hlg h_valuation_bound_7 (zpow_ne_zero _ pi_ne_zero_2)).1 hb
      rw [map_zpow₀, angular_component_pow_int h_val_lt_one, hπ] at specialized_chart_implication
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x opaque_X_property_from_group_data).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 opaque_X_property_from_group_data
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with pi_def_eq
    set δ := (A.H s.1).δ s.2 with h_det_eq_2
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) bound_on_bind_one_pow_lie_lattice_entry_bounds
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(multi_index_state_construction.2 g hg).1, (multi_index_state_construction.2 g hg).2.1⟩

theorem lift_satisfies_strong_condition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (hfl : derivation_kernel_condition D) (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : representation_with_bound (A.H s.1).tovaluation_family_structure s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (prefix_filter_set : Set F) (multi_index_state_construction : A.valuation_admissibility_condition prefix_filter_set s (S.w d)) :
    valuation_direction_compatibility S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) prefix_filter_set d :=
  ⟨_, lift_satisfies_extended_condition A hfl S d s A' B' C' hd hδ prefix_filter_set multi_index_state_construction⟩

theorem well_def_of_eq_w {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.base_valuation x = S.base_valuation y :=
  le_antisymm ((weight_monotone_and_p_small S d).1 x y h.le) ((weight_monotone_and_p_small S d).1 y x h.ge)

theorem induced_valuation_odd_weight {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : valuation_family_structure D z c) (A B C : F → F) (hd : representation_with_bound H a A B C)
    (hodd : Odd (valuation_int_part (S.w d (z - algebraMap _ F a))))
    (ball_bounded_prop : ∀ g h, (∀ ρ, good_sequence_properties c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    is_special_element_valuation_dichotomy_main S.base_valuation (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (weight_monotone_and_p_small S d).1
  have exists_block_diagonal_realization : valuation_int_part (0 : Γ) = 0 := by simp [valuation_int_part]
  have height_of_finite_family_nonneg : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, exists_block_diagonal_realization] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 height_of_finite_family_nonneg
  refine ⟨height_of_finite_family_nonneg, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have kernel_nonzero_3 : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg valuation_int_part heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (gamma_arithmetic_properties _ _ hwx hwx).2.1, (gamma_arithmetic_properties _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (gamma_arithmetic_properties _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) kernel_nonzero_3
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact well_def_of_eq_w S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact well_def_of_eq_w S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact ball_bounded_prop _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem derivation_valuation_inequality_taylor_coefficient_lift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : valuation_family_structure D z c)
    (w : Valuation F Γ) (ball_bounded_prop : ∀ g h, (∀ ρ, good_sequence_properties c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply ball_bounded_prop
  intro ρ hρ
  have h_delta_bound_4 : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.iterated_derivation_evaluation a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have boolean_component_weight : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have kernel_nonzero_3 : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact h_delta_bound_4
    rw [div_eq_one_iff_eq kernel_nonzero_3] at hg
    exact hg
  have hl := H.realized_L_lipschitz a ρ hρ g
  rw [map_mul, map_mul, boolean_component_weight]
  rw [map_mul] at hl
  exact hl

theorem induced_map_deriv_product_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (t : F) (hB : alg_indep_data_algebraic_independence_bounding S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.base_valuation (D (τ d)) * S.base_valuation t = S.base_valuation (τ d) * S.base_valuation (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (weight_monotone_and_p_small S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.base_valuation (τ d)), mul_comm (S.base_valuation (D (τ d)))]
  exact h2

theorem deriv_nonzero_weight_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (t : F) (hB : alg_indep_data_algebraic_independence_bounding S t) (h_diff_det : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      valuation_int_part (S.w d g) + valuation_int_part (S.w d (D (τ d))) ≤ valuation_int_part (S.w d (D g)) + valuation_int_part (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact h_diff_det (map_zero D)
  have h_valuation_bound_7 : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_diff_det))
      heq.symm
  refine ⟨h_valuation_bound_7, ?_⟩
  obtain ⟨g_nonzero_tau, h_second_component⟩ := hτ d
  have hrel := induced_map_deriv_product_identity S t hB τ hlip d
  have hw0 : S.base_valuation (D g * τ d) = S.base_valuation (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.base_valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.base_valuation (D g) * S.base_valuation (τ d) * S.base_valuation t = (S.base_valuation (D g) * S.base_valuation t) * S.base_valuation (τ d) := by ac_rfl
      _ = S.base_valuation g * (S.base_valuation (τ d) * S.base_valuation (D t)) := by rw [heq]; ac_rfl
      _ = S.base_valuation g * S.base_valuation (D (τ d)) * S.base_valuation t := by rw [← hrel]; ac_rfl
  have hlg : log_cubed_bound (S.w d (D g * τ d)) = log_cubed_bound (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero h_valuation_bound_7 g_nonzero_tau)
  have norm_of_two_eq_half : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg h_second_component)
  rcases ((gamma_arithmetic_properties _ _ n1 norm_of_two_eq_half).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (gamma_arithmetic_properties _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 h_second_component)).2.1,
      (gamma_arithmetic_properties _ _ ((Valuation.ne_zero_iff _).2 h_valuation_bound_7) ((Valuation.ne_zero_iff _).2 g_nonzero_tau)).2.1]
      at h
    linarith

theorem deriv_weight_nonneg_at_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (t : F) (hB : alg_indep_data_algebraic_independence_bounding S t) (h_diff_det : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, valuation_int_part (S.w d (τ d)) - valuation_int_part (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.base_valuation (D g * t) = S.base_valuation g * S.base_valuation (D t)) (d : S.Dir)
    (hz : valuation_int_part (S.w d g) = 0) : 0 ≤ valuation_int_part (S.w d (D g)) := by
  have h_valuation_bound_7 := (deriv_nonzero_weight_bound S t hB h_diff_det τ hτ hlip g hg heq d).1
  have h_delta_ne_zero : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact h_delta_ne_zero hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := gamma_arithmetic_properties (1 : Γ) 1 one_ne_zero one_ne_zero
  have h_log_cubed_zero : log_cubed_bound (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have h_deriv_expansion : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h_kronecker_delta_11 : S.base_valuation (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have h_valuation_zero_3 : valuation_int_part (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have h_w_ne_zero_5 : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have h_w_c_inv_g : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have kernel_nonzero_3 : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (gamma_arithmetic_properties _ _ kernel_nonzero_3 one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, h_kronecker_delta_11, h_log_cubed_zero]
    · rw [map_mul, (gamma_arithmetic_properties _ _ h_w_ne_zero_5 ((Valuation.ne_zero_iff _).2 hg)).2.1, h_valuation_zero_3, hz,
        h_val_ge_one, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq h_w_c_inv_g)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have h_derivative_extension : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, h_deriv_expansion]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    intro h0
    have := h_derivative_extension
    rw [h0, map_zero] at this
    exact mul_ne_zero hci h_valuation_bound_7 this.symm
  have h_s_w_ne_zero : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 height_bound_with_discriminant_height_and_lattice_definitions
  have h_log_cubed_le_zero : log_cubed_bound (S.w d h) ≤ 0 := by
    rcases ((gamma_arithmetic_properties _ _ h_s_w_ne_zero one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have delta_le_one : S.base_valuation h ≤ 1 := by
    refine ((gamma_arithmetic_properties _ _ ((Valuation.ne_zero_iff _).2 height_bound_with_discriminant_height_and_lattice_definitions) one_ne_zero).2.2.2.2.1).2 ?_
    rw [h_log_cubed_zero, h_val_ge_one, S.valuation_int_zero, ← S.size d]
    rcases lt_or_eq_of_le h_log_cubed_le_zero with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have h_kronecker_ne_zero_4 : S.base_valuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 h_diff_det
  have h_kronecker_delta_eq_4 : S.base_valuation (D h * t) = S.base_valuation (D t) := by
    rw [h_derivative_extension, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, h_kronecker_delta_11, one_mul]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : S.base_valuation (D h * t) ≤ S.base_valuation h * S.base_valuation (D t) := hB.2 h
  have h_boundary_map : S.base_valuation h * S.base_valuation (D t) ≤ S.base_valuation (D t) := mul_le_of_le_one_left' delta_le_one
  have h_kronecker_multiplicative : S.base_valuation (D h * t) = S.base_valuation h * S.base_valuation (D t) :=
    le_antisymm homogeneous_poly_eval_bound_galois_valuation_analytic_structure (by rw [h_kronecker_delta_eq_4]; exact h_boundary_map)
  have delta_eq_one : S.base_valuation h = 1 := by
    apply mul_right_cancel₀ h_kronecker_ne_zero_4
    rw [one_mul, ← h_kronecker_multiplicative, h_kronecker_delta_eq_4]
  have h_val_ge_one_3 : 1 ≤ valuation_int_part (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((gamma_arithmetic_properties _ _ one_ne_zero h_s_w_ne_zero).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [h_log_cubed_zero, S.size, delta_eq_one, h_log_cubed_zero]
    · rw [h_val_ge_one]; omega
  obtain ⟨-, hk⟩ := deriv_nonzero_weight_bound S t hB h_diff_det τ hτ hlip h height_bound_with_discriminant_height_and_lattice_definitions h_kronecker_multiplicative d
  have val_int_part_eq : valuation_int_part (S.w d (D h)) = valuation_int_part (S.w d (D g)) := by
    rw [h_derivative_extension, map_mul, (gamma_arithmetic_properties _ _ h_w_ne_zero_5 ((Valuation.ne_zero_iff _).2 h_valuation_bound_7)).2.1, h_valuation_zero_3,
      zero_add]
  have := h1 d
  linarith

theorem restricted_weight_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (t : F) (hB : alg_indep_data_algebraic_independence_bounding S t) (h_diff_det : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, valuation_int_part (S.w d (τ d)) - valuation_int_part (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, valuation_int_part (S.w d (τ d)) - valuation_int_part (S.w d (D (τ d))) ≤ 0) : set_derivative_valuation_condition S X := by
  refine ⟨t, hB, h_diff_det, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := deriv_nonzero_weight_bound S t hB h_diff_det τ hτ hlip g hg heq d
  have ha : valuation_int_part (S.w d g) - 1 ≤ valuation_int_part (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun h_w => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le h_w with hpos | house_zero_eq_zero_house_function_and_theta_polynomials
    · linarith
    · exact deriv_weight_nonneg_at_zero S t hB h_diff_det τ hτ hlip h1 g hg heq d house_zero_eq_zero_house_function_and_theta_polynomials.symm
  · have := h0 d hX
    linarith

theorem log_weight_zero_iff_one (γ : Γ) (hγ : γ ≠ 0) (hl : log_cubed_bound γ = 0) : valuation_int_part γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [log_cubed_bound] using hl
  have ho : valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [valuation_int_part]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem unit_valuation_iff_le_one {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (g : F) (hg : g ≠ 0) : valuation_int_part (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have kernel_nonzero_3 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [log_weight_zero_iff_one (v g) kernel_nonzero_3 (boolean_component_weight.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero_3)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem valuation_lt_one_iff_inv_gt_one {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have kernel_nonzero_3 : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero_3), not_le]

theorem equivalent_valuations_agree {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (boolean_component_weight : theory_with_continuous_lub K v) (hv' : theory_with_continuous_lub K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (valuation_int_part (v g) ≠ 0 ↔ valuation_int_part (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, unit_valuation_iff_le_one v boolean_component_weight g hg, unit_valuation_iff_le_one v' hv' g hg, h g, h g⁻¹]
  · rw [valuation_lt_one_iff_inv_gt_one v g hg, valuation_lt_one_iff_inv_gt_one v' g hg, h g⁻¹]

theorem padic_norm_p_le_norm_2 (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem algebra_map_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (ball_bounded_prop : A.dense_subspace_structure s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply ball_bounded_prop.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have kernel_nonzero_3 : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 kernel_nonzero_3
  have hlg : log_cubed_bound (V (algebraMap _ F x)) ≤
      log_cubed_bound (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have specialized_chart_implication : valuation_int_part (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      valuation_int_part (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(gamma_arithmetic_properties _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, specialized_chart_implication⟩

theorem valuation_compatibility_condition_taylor_coefficient_lift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (S : complex_structure_derivation_valuation_complex 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (ball_bounded_prop : A.dense_subspace_structure s (S.w d)) (prefix_filter_set : Set F)
    (multi_index_state_construction : A.valuation_admissibility_condition prefix_filter_set s (S.w d)) (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub (PadicAlgCl p) v)
    (h_c_prime : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    resolution_approximation_system 2 (PadicAlgCl p) prefix_filter_set (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with h_u_exists_2
  have hu : theory_with_continuous_lub (PadicAlgCl p) u := ((A.H s.1).place s.2 multi_index_state_construction.1).1
  have left_kernel_of_one_minus_eps := equivalent_valuations_agree v u boolean_component_weight hu h_c_prime
  refine ⟨fun g hg => ⟨fun h => (h_c_prime g).2 ((multi_index_state_construction.2 g hg).2.1 h), fun c hc h =>
    (multi_index_state_construction.2 g hg).2.2 c hc ((left_kernel_of_one_minus_eps (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', height_eq_one_when_in_ring, height_of_pair_u_one⟩ := ((A.H s.1).centre s.2 g multi_index_state_construction.1).2 c hc ((left_kernel_of_one_minus_eps _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (left_kernel_of_one_minus_eps _).2.2 height_eq_one_when_in_ring
  · rw [hδ, (A.H s.1).subfield_x, ← map_sub]
    exact algebra_map_valuation_bound A s ball_bounded_prop (t' - c * l c) c hc
      (height_of_pair_u_one.trans (mul_le_mul_of_nonneg_right (padic_norm_p_le_norm_2 p) (norm_nonneg _)))

theorem deriv_of_z_nonzero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : full_covering_structure l D)
    (hA : A.approximation_conditions_one_point_action_gl_transform) (hfl : derivation_kernel_condition D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end taylor_coefficient_lift

theorem taylor_coefficient_lift : implication_chain_p2_cover := by
  intro hN hS hF p _ F _ _ D hp l A h_move_eq_2 hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have norm_nonneg_z : D (A.z (A.mk_valuation_data_entropy_decomposition_determinant ⟨A.root, t0 true⟩).1) ≠ 0 := taylor_coefficient_lift.deriv_of_z_nonzero A h_move_eq_2 hfl _
  let base' : Set F := insert (A.z (A.mk_valuation_data_entropy_decomposition_determinant ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (taylor_coefficient_lift.lift_taylor_coefficient A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply taylor_coefficient_lift.nonempty_dir_preserved A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using norm_nonneg_z)
    exact ⟨x, ⟨d⟩⟩
  have ball_bounded_prop : ∀ x (d : (N.S x).Dir), A.dense_subspace_structure (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.upper_set ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.upper_set ⟨x, d⟩).2.1
  have h_frobenius_defect_eq : ∀ x (d : (N.S x).Dir),
      taylor_coefficient_lift.representation_with_bound (A.H (N.src ⟨x, d⟩).1).tovaluation_family_structure (N.src ⟨x, d⟩).2
      (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).1 (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).2.1
      (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => taylor_coefficient_lift.taylor_coefficients_satisfy_condition_p2 hS rfl A h_move_eq_2 _ (ball_bounded_prop x d).1
  have hq : ∀ x (d : (N.S x).Dir), taylor_coefficient_lift.lift_taylor_coefficient A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).1 (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).2.1
        (taylor_coefficient_lift.c_vertex_element A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (taylor_coefficient_lift.lift_taylor_coefficient A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have kernel_nonzero_3 : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (ball_bounded_prop x d).2.1
    rw [h, map_zero] at this
    simp [valuation_int_part] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => taylor_coefficient_lift.lift_taylor_coefficient A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    total_coefficient_gap := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    set_deriv_val_cond := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact taylor_coefficient_lift.lift_weight_bound_p_equals_2 rfl hF (N.S x) d (A.H _).tovaluation_family_structure _ _ _ (h_frobenius_defect_eq x d)
      (ball_bounded_prop x d).2.1 (ball_bounded_prop x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := taylor_coefficient_lift.lift_satisfies_base_condition A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_frobenius_defect_eq x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (taylor_coefficient_lift.lift_satisfies_strong_condition A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (h_frobenius_defect_eq x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine taylor_coefficient_lift.restricted_weight_condition (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact taylor_coefficient_lift.induced_valuation_odd_weight (N.S x) d0 (A.H _).tovaluation_family_structure _ _ _ (h_frobenius_defect_eq x d0) (ball_bounded_prop x d0).2.1
        (ball_bounded_prop x d0).2.2
    · intro g
      rw [← map_mul]
      exact (taylor_coefficient_lift.weight_monotone_and_p_small (N.S x) d0).1 _ _
        (taylor_coefficient_lift.derivation_valuation_inequality_taylor_coefficient_lift (A.H _).tovaluation_family_structure _ (ball_bounded_prop x d0).2.2 g)
    · rw [hDz]
      exact taylor_coefficient_lift.deriv_of_z_nonzero A h_move_eq_2 hfl _
    · intro d
      refine ⟨kernel_nonzero_3 x d, ?_⟩
      rw [hDz]
      exact taylor_coefficient_lift.deriv_of_z_nonzero A h_move_eq_2 hfl _
    · intro d g
      exact taylor_coefficient_lift.derivation_valuation_inequality_taylor_coefficient_lift (A.H _).tovaluation_family_structure _ (ball_bounded_prop x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.upper_set ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.sum_val_inf x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v boolean_component_weight ⟨g, hg, specialized_chart_implication⟩
    obtain ⟨i, a, opaque_X_property_from_group_data, h_c_prime⟩ := A.all v boolean_component_weight ⟨g, specialized_chart_implication⟩
    have h_valuation_zero_4 : valuation_int_part ((A.H i).u a g) ≠ 0 :=
      (taylor_coefficient_lift.equivalent_valuations_agree v _ boolean_component_weight ((A.H i).place a opaque_X_property_from_group_data).1 h_c_prime g).1.1 specialized_chart_implication
    obtain ⟨⟨x, d⟩, orthogonal_bracket_yields_scalar, multi_index_state_construction⟩ := N.marks i a opaque_X_property_from_group_data ⟨g, hsub g hg, h_valuation_zero_4⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← orthogonal_bracket_yields_scalar] at multi_index_state_construction
    have h_v_le_one_iff : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [orthogonal_bracket_yields_scalar]
      exact h_c_prime
    exact taylor_coefficient_lift.valuation_compatibility_condition_taylor_coefficient_lift A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (ball_bounded_prop x d) _ multi_index_state_construction v boolean_component_weight
      h_v_le_one_iff
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).subfield_x]
  · rintro v boolean_component_weight ⟨g, hg, specialized_chart_implication⟩
    obtain ⟨i, a, opaque_X_property_from_group_data, h_c_prime⟩ := A.all v boolean_component_weight ⟨g, specialized_chart_implication⟩
    have h_valuation_zero_4 : valuation_int_part ((A.H i).u a g) ≠ 0 :=
      (taylor_coefficient_lift.equivalent_valuations_agree v _ boolean_component_weight ((A.H i).place a opaque_X_property_from_group_data).1 h_c_prime g).1.1 specialized_chart_implication
    obtain ⟨⟨x, d⟩, orthogonal_bracket_yields_scalar, multi_index_state_construction⟩ := N.marks i a opaque_X_property_from_group_data ⟨g, hsub g hg, h_valuation_zero_4⟩
    refine ⟨x, d, (A.H i).u a, h_c_prime, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← orthogonal_bracket_yields_scalar] at multi_index_state_construction
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [orthogonal_bracket_yields_scalar]
    rw [hu]
    exact taylor_coefficient_lift.lift_satisfies_extended_condition A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (h_frobenius_defect_eq x d)
      (hδ x d) _ multi_index_state_construction

end bounded_height_framework.valuation_geometric_conditions
