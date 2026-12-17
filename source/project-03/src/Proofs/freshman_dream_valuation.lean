module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open Polynomial
open scoped NNReal

namespace dense_data_structure

section short_element_data

theorem pth_power_surjectivity_on_subfield {L : Type*} [Field L] (k : Subfield L) {p : ℕ} (hp : p.Prime)
    (hpk : (p : k) = 0) {w : L} {a : k} (hw : w ^ p = a) {q : k[X]} (hq : aeval w q = 0)
    (hq' : aeval w (derivative q) ≠ 0) : ∃ b : k, b ^ p = a := by
  by_contra h
  push_neg at h
  have hirr := X_pow_sub_C_irreducible_of_prime hp h
  have h_nat_degree_bound_3 : (X ^ p - C a).Monic := monic_X_pow_sub_C a hp.ne_zero
  have bounded_integral_power_and_root : aeval w (X ^ p - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw]; exact sub_self _
  have exists_orthogonal_nilpotent_element := minpoly.eq_of_irreducible_of_monic hirr bounded_integral_power_and_root h_nat_degree_bound_3
  obtain ⟨r, hr⟩ := minpoly.dvd k w hq
  have hd : derivative (X ^ p - C a : k[X]) = 0 := by simp [derivative_X_pow, hpk]
  apply hq'
  rw [hr, ← exists_orthogonal_nilpotent_element, derivative_mul, hd, zero_mul, zero_add, map_mul, bounded_integral_power_and_root, zero_mul]

variable {F : Type} [Field F]

theorem is_unit_iff_valuation_not_lt_one (v : Valuation F ℝ≥0) (x : v.valuationSubring) : IsUnit x ↔ ¬ v (x : F) < 1 := by
  have hx : v (x : F) ≤ 1 := x.2
  constructor
  · intro hu h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : (x : F) * (b : F) = 1 := by simpa using congrArg Subtype.val hb
    have hb1 : v (b : F) ≤ 1 := b.2
    have h2 : v ((x : F) * (b : F)) < 1 := by
      rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hb1) h
    rw [h1, map_one] at h2
    exact lt_irrefl _ h2
  · intro h
    have hx1 : v (x : F) = 1 := le_antisymm hx (not_lt.1 h)
    have hx0 : (x : F) ≠ 0 := fun h0 => by rw [h0, map_zero] at hx1; exact zero_ne_one hx1
    have hinv : v (x : F)⁻¹ ≤ 1 := by rw [map_inv₀, hx1, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨(x : F)⁻¹, hinv⟩, Subtype.ext (by simp [hx0])⟩

theorem residue_zero_iff_val_lt_one_dual_hensel_bounded_subring (v : Valuation F ℝ≥0) (x : v.valuationSubring) :
    IsLocalRing.residue _ x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_valuation_not_lt_one, not_not]

theorem exists_pth_power_approx_in_subfield {v : Valuation F ℝ≥0} {g : ℕ} {T : Fin g → F} (hT : dual_separation_condition v T)
    (K : Subfield F) (hTK : ∀ i, T i ∈ K) {p : ℕ} (hp : p.Prime) (h_selector_def : v (p : F) < 1) {u w : F} (hu : u ∈ K)
    (hu1 : v u ≤ 1) (huw : v (u - w ^ p) < 1) : ∃ t ∈ K, v (u - t ^ p) < 1 := by
  classical
  set A := v.valuationSubring
  let res : A →+* IsLocalRing.ResidueField A := IsLocalRing.residue A
  have hres : ∀ x : A, res x = 0 ↔ v (x : F) < 1 := residue_zero_iff_val_lt_one_dual_hensel_bounded_subring v
  have hw1 : v w ≤ 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 < v (w ^ p) := by rw [map_pow]; exact one_lt_pow₀ h hp.ne_zero
    rw [Valuation.map_sub_swap, v.map_sub_eq_of_lt_left (lt_of_le_of_lt hu1 h1)] at huw
    exact lt_irrefl _ (huw.trans h1)
  let k : Subfield (IsLocalRing.ResidueField A) :=
    { carrier := {z | ∃ x : A, (x : F) ∈ K ∧ res x = z}
      mul_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, K.mul_mem hx hy, map_mul res x y⟩
      one_mem' := ⟨1, K.one_mem, map_one res⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, K.add_mem hx hy, map_add res x y⟩
      zero_mem' := ⟨0, K.zero_mem, map_zero res⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨-x, K.neg_mem hx, map_neg res x⟩
      inv_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        by_cases h : v (x : F) < 1
        · rw [(hres x).2 h, inv_zero]
          exact ⟨0, K.zero_mem, map_zero res⟩
        · obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 ((is_unit_iff_valuation_not_lt_one v x).2 h)
          have h1 : (x : F) * (y : F) = 1 := by simpa using congrArg Subtype.val hy
          refine ⟨y, ?_, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hy, map_one])⟩
          rw [eq_inv_of_mul_eq_one_right h1]
          exact K.inv_mem hx }
  let h_spec_map_eq : A := ⟨w, hw1⟩
  let pi_pow_mem_A : A := ⟨u, hu1⟩
  have h_v_sub_lt_one : v (w ^ p - u) < 1 := by rwa [Valuation.map_sub_swap]
  have hwu : res h_spec_map_eq ^ p = res pi_pow_mem_A := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, hres]
    simpa [h_spec_map_eq, pi_pow_mem_A] using h_v_sub_lt_one
  obtain ⟨q, hqc, zero_character_bounded_denominator, integral_valued_implies_bounded_denominator⟩ := hT w hw1
  have h_coeff_bounded : q ∈ Polynomial.lifts A.subtype :=
    (lifts_iff_coeff_lifts q).2 fun n => ⟨⟨q.coeff n, (hqc n).2⟩, rfl⟩
  obtain ⟨bounding_function_computation_height_and_lattice_definitions, h_coeff_bounded⟩ := (mem_lifts q).1 h_coeff_bounded
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ P : A[X], ((P.eval h_spec_map_eq : A) : F) = (P.map A.subtype).eval w := fun P => by
    rw [eval_map]; exact (eval₂_hom A.subtype h_spec_map_eq).symm
  have h_eval_commutes_2 : ∀ P : A[X], res (P.eval h_spec_map_eq) = (P.map res).eval (res h_spec_map_eq) := fun P => by
    rw [eval_map, eval₂_hom]
  have h_res_eq_zero : res (bounding_function_computation_height_and_lattice_definitions.eval h_spec_map_eq) = 0 := (hres _).2 (by rw [homogeneous_form_eval_diophantine_approximation_main_2, h_coeff_bounded]; exact zero_character_bounded_denominator)
  have h_deriv_ne_zero_2 : res (bounding_function_computation_height_and_lattice_definitions.derivative.eval h_spec_map_eq) ≠ 0 := fun h => by
    have h' := (hres _).1 h
    rw [homogeneous_form_eval_diophantine_approximation_main_2, ← derivative_map, h_coeff_bounded, integral_valued_implies_bounded_denominator] at h'
    exact lt_irrefl _ h'
  have hlift : bounding_function_computation_height_and_lattice_definitions.map res ∈ Polynomial.lifts (algebraMap k (IsLocalRing.ResidueField A)) := by
    refine (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨res (bounding_function_computation_height_and_lattice_definitions.coeff n), bounding_function_computation_height_and_lattice_definitions.coeff n, ?_, rfl⟩, by rw [coeff_map]; rfl⟩
    have e : ((bounding_function_computation_height_and_lattice_definitions.coeff n : A) : F) = q.coeff n := by rw [← h_coeff_bounded, coeff_map]; rfl
    rw [e]
    exact Subfield.closure_le.2 (Set.range_subset_iff.2 hTK) (hqc n).1
  obtain ⟨mod_p_ring_hom, q_in_weight_submodule⟩ := (mem_lifts _).1 hlift
  have uniformizer_prop : res (p : A) = 0 := (hres _).2 (by simpa using h_selector_def)
  have hpk : (p : k) = 0 := by
    apply Subtype.ext
    rw [map_natCast] at uniformizer_prop
    simpa using uniformizer_prop
  obtain ⟨b, hb⟩ := pth_power_surjectivity_on_subfield k hp hpk (w := res h_spec_map_eq) (a := ⟨res pi_pow_mem_A, pi_pow_mem_A, hu, rfl⟩) hwu
    (q := mod_p_ring_hom) (by rw [aeval_def, ← eval_map, q_in_weight_submodule, ← h_eval_commutes_2, h_res_eq_zero])
    (by rw [aeval_def, ← eval_map, ← derivative_map, q_in_weight_submodule, derivative_map, ← h_eval_commutes_2]; exact h_deriv_ne_zero_2)
  obtain ⟨exponential_map_definition, weighted_sum_bound_sieve_approximation_implications, product_valuation_bound_relation_valuation_construction⟩ := b.2
  refine ⟨exponential_map_definition, weighted_sum_bound_sieve_approximation_implications, ?_⟩
  have hb' : (b : IsLocalRing.ResidueField A) ^ p = res pi_pow_mem_A := by simpa using congrArg Subtype.val hb
  have h1 : res (pi_pow_mem_A - exponential_map_definition ^ p) = 0 := by rw [map_sub, map_pow, product_valuation_bound_relation_valuation_construction, hb', sub_self]
  simpa [pi_pow_mem_A] using (hres _).1 h1

end short_element_data

section Values

variable {F : Type} [Field F] (v : Valuation F ℝ≥0)

theorem valuation_nat_bounded_by_one (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (v.map_add _ _).trans (max_le ih (by simp))

theorem freshman_dream_binomial_bound {p : ℕ} (hp : p.Prime) (x y : F) {g : ℝ≥0}
    (hg : ∀ m, 0 < m → m < p → v x ^ m * v y ^ (p - m) ≤ g) :
    v ((x + y) ^ p - x ^ p - y ^ p) ≤ v (p : F) * g := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have key : (x + y) ^ (n + 1) - x ^ (n + 1) - y ^ (n + 1) =
      ∑ m ∈ Finset.range n, x ^ (m + 1) * y ^ (n - m) * ((n + 1).choose (m + 1) : F) := by
    rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, one_mul, Nat.sub_self,
      Nat.sub_zero, Nat.add_sub_add_right]
    ring
  rw [key]
  refine v.map_sum_le fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  obtain ⟨k, hk⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) (by omega)
  have hg' := hg (m + 1) (by omega) (by omega)
  rw [Nat.add_sub_add_right] at hg'
  rw [hk, Nat.cast_mul, map_mul, map_mul, map_mul, map_pow, map_pow]
  calc v x ^ (m + 1) * v y ^ (n - m) * (v ((n + 1 : ℕ) : F) * v (k : F))
      ≤ g * (v ((n + 1 : ℕ) : F) * 1) := by gcongr; exact valuation_nat_bounded_by_one v k
    _ = v ((n + 1 : ℕ) : F) * g := by ring

theorem freshman_dream_max_bound {p : ℕ} (hp : p.Prime) (x y : F) :
    v ((x + y) ^ p - x ^ p - y ^ p) ≤ v (p : F) * max (v x) (v y) ^ p :=
  freshman_dream_binomial_bound v hp x y fun m _ hm => by
    calc v x ^ m * v y ^ (p - m) ≤ max (v x) (v y) ^ m * max (v x) (v y) ^ (p - m) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = max (v x) (v y) ^ p := by rw [← pow_add, Nat.add_sub_cancel' hm.le]

theorem freshman_dream_unit_bound {p : ℕ} (hp : p.Prime) (y : F) (hy : v y ≤ 1) :
    v ((y + 1) ^ p - y ^ p - 1) ≤ v (p : F) * v y := by
  have h := freshman_dream_binomial_bound v hp y 1 (g := v y) fun m h0 _ => by
    rw [map_one, one_pow, mul_one]; exact pow_le_of_le_one zero_le hy h0.ne'
  rwa [one_pow] at h

theorem valuation_eq_one_preserved_dual_freshman_dream_pth_power {x z : F} (hx : v x = 1) (hxz : v (x - z) < 1) : v z = 1 := by
  have e : z = x - (x - z) := by ring
  rw [e, v.map_sub_eq_of_lt_left (by rwa [hx]), hx]

theorem valuation_sub_lt_bound {x y : F} {g : ℝ≥0} (hx : v x < g) (hy : v y < g) : v (x - y) < g := by
  rw [sub_eq_add_neg]; exact v.map_add_lt hx (by rwa [Valuation.map_neg])

end Values

section main_existence_bounded_approximation_arrays

variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {s : ultrametric_data} {v : Valuation F ℝ≥0} {ζ : dual_algebraic_closure_Q}

def is_special_form (s : ultrametric_data) (v : Valuation F ℝ≥0) (ζ : dual_algebraic_closure_Q) (g : F) : Prop :=
  ∃ (c : dual_algebraic_closure_Q) (u : F), s.v (ζ - 1) < s.v c ∧ s.v c ≤ 1 ∧ v u ≤ 1 ∧ g = 1 + algebraMap dual_algebraic_closure_Q F c ^ s.p * u ∧
    ∀ t, 1 ≤ v (u - t ^ s.p)

def is_approximately_pth_power (s : ultrametric_data) (v : Valuation F ℝ≥0) (ζ : dual_algebraic_closure_Q) (θ : ℝ≥0) (f : F) : Prop :=
  ∃ h, v h = 1 ∧ (v (f / h ^ s.p - 1) ≤ θ ∨ is_special_form s v ζ (f / h ^ s.p))

theorem is_approximately_pth_power.is_approximately_pth_power_scale_invariant {θ : ℝ≥0} {f h : F} (hh : v h = 1) (H : is_approximately_pth_power s v ζ θ (f / h ^ s.p)) :
    is_approximately_pth_power s v ζ θ f := by
  obtain ⟨h', hh', H'⟩ := H
  refine ⟨h * h', by rw [map_mul, hh, hh', one_mul], ?_⟩
  rwa [mul_pow, ← div_div]

theorem is_approximately_pth_power.weight_dominate {θ : ℝ≥0} {f : F} (H : v (f - 1) ≤ θ) : is_approximately_pth_power s v ζ θ f :=
  ⟨1, map_one v, Or.inl (by simpa using H)⟩

theorem predicate_via_approximation {f G S : F} {θ : ℝ≥0} (h_left_inverse : v (s.p : F) * v G ≤ θ) (hG : v G < 1)
    (h_log_height_5 : v (G ^ s.p - S) ≤ θ) (hy : v (f - 1 - S) ≤ θ) : is_approximately_pth_power s v ζ θ f := by
  have hh : v (G + 1) = 1 := by rw [v.map_add_eq_of_lt_right (by rwa [v.map_one]), v.map_one]
  have height_bound_with_discriminant_height_and_lattice_definitions : G + 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hh; exact zero_ne_one hh
  have hE : v (f - (G + 1) ^ s.p) ≤ θ := by
    have e : f - (G + 1) ^ s.p = (f - 1 - S) - (G ^ s.p - S) - ((G + 1) ^ s.p - G ^ s.p - 1) := by ring
    rw [e]
    exact v.map_sub_le (v.map_sub_le hy h_log_height_5) ((freshman_dream_unit_bound v s.prime G hG.le).trans h_left_inverse)
  refine ⟨G + 1, hh, Or.inl ?_⟩
  rw [div_sub_one (pow_ne_zero _ height_bound_with_discriminant_height_and_lattice_definitions), map_div₀, map_pow, hh, one_pow, div_one]
  exact hE

theorem predicate_via_special_form {f G S u : F} {c : dual_algebraic_closure_Q} {θ : ℝ≥0} (h_left_inverse : v (s.p : F) * v G ≤ θ) (hG : v G < 1)
    (h_log_height_5 : v (G ^ s.p - S) ≤ θ) (theta_lt_val : θ < v (f - 1 - S)) (hy1 : v (f - 1 - S) < 1)
    (hcu : f - 1 - S = algebraMap dual_algebraic_closure_Q F c ^ s.p * u) (hc : v (algebraMap dual_algebraic_closure_Q F c) = s.v c) (hu : v u = 1)
    (hno : ∀ t, 1 ≤ v (u - t ^ s.p)) (zero_lin_term_eq_one : s.v (ζ - 1) ^ s.p ≤ θ) : is_approximately_pth_power s v ζ θ f := by
  have hp := s.prime
  have hh : v (G + 1) = 1 := by rw [v.map_add_eq_of_lt_right (by rwa [v.map_one]), v.map_one]
  have height_bound_with_discriminant_height_and_lattice_definitions : G + 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hh; exact zero_ne_one hh
  have hvy : v (f - 1 - S) = s.v c ^ s.p := by rw [hcu, map_mul, map_pow, hc, hu, mul_one]
  have hy0 : 0 < v (f - 1 - S) := lt_of_le_of_lt zero_le theta_lt_val
  have valuation_compat_3 : algebraMap dual_algebraic_closure_Q F c ^ s.p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hcu; rw [hcu, map_zero] at hy0; exact lt_irrefl _ hy0
  have hE : v (f - (G + 1) ^ s.p - (f - 1 - S)) ≤ θ := by
    have e : f - (G + 1) ^ s.p - (f - 1 - S) = -(G ^ s.p - S) - ((G + 1) ^ s.p - G ^ s.p - 1) := by ring
    rw [e]
    exact v.map_sub_le (by rw [Valuation.map_neg]; exact h_log_height_5) ((freshman_dream_unit_bound v hp G hG.le).trans h_left_inverse)
  have norm_le_one_2 : v (1 - (G + 1) ^ s.p) < 1 := by
    have e : 1 - (G + 1) ^ s.p = -(((G + 1) ^ s.p - G ^ s.p - 1) + G ^ s.p) := by ring
    rw [e, Valuation.map_neg]
    refine v.map_add_lt ((freshman_dream_unit_bound v hp G hG.le).trans_lt ?_) ?_
    · exact mul_lt_one_of_nonneg_of_lt_one_right (valuation_nat_bounded_by_one v _) zero_le hG
    · rw [map_pow]; exact pow_lt_one₀ zero_le hG hp.ne_zero
  set u' := (f / (G + 1) ^ s.p - 1) / algebraMap dual_algebraic_closure_Q F c ^ s.p with hu'
  have v_le_bound_expr : (u' - u) * ((G + 1) ^ s.p * algebraMap dual_algebraic_closure_Q F c ^ s.p) =
      (f - (G + 1) ^ s.p - (f - 1 - S)) + (f - 1 - S) * (1 - (G + 1) ^ s.p) := by
    rw [hcu, hu']
    field_simp
    ring
  have hlt : v ((f - (G + 1) ^ s.p - (f - 1 - S)) + (f - 1 - S) * (1 - (G + 1) ^ s.p)) < v (f - 1 - S) := by
    refine v.map_add_lt (lt_of_le_of_lt hE theta_lt_val) ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_right hy0 norm_le_one_2
  have hvu : v (u' - u) < 1 := by
    rw [← v_le_bound_expr, map_mul, map_mul, map_pow, hh, one_pow, one_mul, map_pow, hc, ← hvy] at hlt
    exact lt_of_mul_lt_mul_right (by rwa [one_mul]) zero_le
  refine ⟨G + 1, hh, Or.inr ⟨c, u', ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact lt_of_pow_lt_pow_left₀ s.p zero_le (zero_lin_term_eq_one.trans_lt (theta_lt_val.trans_eq hvy))
  · by_contra h1
    push_neg at h1
    have := one_lt_pow₀ h1 hp.ne_zero
    rw [← hvy] at this
    exact lt_irrefl _ (this.trans hy1)
  · have e : u' = u + (u' - u) := by ring
    rw [e]
    exact (v.map_add _ _).trans (max_le hu.le hvu.le)
  · rw [hu', mul_div_cancel₀ _ valuation_compat_3]
    ring
  · intro t
    by_contra h1
    push_neg at h1
    have e : u - t ^ s.p = (u - u') + (u' - t ^ s.p) := by ring
    have h2 : v (u - t ^ s.p) < 1 := by
      rw [e]; exact v.map_add_lt (by rw [Valuation.map_sub_swap]; exact hvu) h1
    exact absurd (hno t) (not_le.2 h2)

theorem quantize_step {g : ℕ} {T : Fin g → F} (hs : dual_place_compatibility s v) (hT : dual_separation_condition v T) (h_selector_def : v (s.p : F) < 1)
    {f : F} {θ : ℝ≥0} (h_siegel_exists : 0 < θ) (hf : v (f - 1) < 1) (zero_lin_term_eq_one : s.v (ζ - 1) ^ s.p ≤ θ)
    (hθ : v (s.p : F) ^ s.p * v (f - 1) ≤ θ ^ s.p) : is_approximately_pth_power s v ζ θ f := by
  classical
  have hp := s.prime
  obtain ⟨K, π, hSK, h_level, pi_ne_zero_2, h_level_bound_2, h_pos_zero_two⟩ := hs.level (insert f (Finset.univ.image T))
  have hfK : f ∈ K := hSK (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
  have hTK : ∀ i, T i ∈ K := fun i =>
    hSK (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_image_of_mem T (Finset.mem_univ i))))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq π hp.pos
  have s_val_pos : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
  have hdisc : ∀ x ∈ K, v x < 1 → v x ≤ s.v π := by
    intro x hx hx1
    by_cases h0 : x = 0
    · rw [h0, map_zero]; exact zero_le
    obtain ⟨m, hm⟩ := h_pos_zero_two x hx h0
    rw [hm] at hx1 ⊢
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
    · rw [zpow_natCast] at hx1 ⊢
      cases k with
      | zero => simp at hx1
      | succ k => exact pow_le_of_le_one zero_le h_level_bound_2.le (Nat.succ_ne_zero k)
    · rw [zpow_neg, zpow_natCast] at hx1
      exact absurd hx1 (not_lt.2 ((one_le_inv₀ (pow_pos s_val_pos k)).2 (pow_le_one₀ zero_le h_level_bound_2.le)))
  have h_left_inverse : ∀ G : F, v G ^ s.p ≤ v (f - 1) → v (s.p : F) * v G ≤ θ := fun G hG => by
    refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hG zero_le).trans hθ
  have hpr : v (s.p : F) * v (f - 1) ≤ θ := by
    refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one zero_le hf.le hp.ne_zero) zero_le).trans hθ
  have h_valuation_lt_one_2 : ∀ G : F, v G ^ s.p ≤ v (f - 1) → v G < 1 := fun G hG => by
    by_contra h
    push_neg at h
    exact absurd (hG.trans_lt hf) (not_lt.2 (one_le_pow₀ h))
  have derivation_coefficient_uniqueness : ∀ j : ℕ, ∀ G S : F, S ∈ K → v (G ^ s.p - S) ≤ θ → v G ^ s.p ≤ v (f - 1) →
      v (f - 1 - S) ≤ v (f - 1) → v (f - 1 - S) * s.v π ^ j ≤ θ → is_approximately_pth_power s v ζ θ f := by
    intro j
    induction j with
    | zero =>
      intro G S _ h_log_height_5 hG _ hj
      exact predicate_via_approximation (h_left_inverse G hG) (h_valuation_lt_one_2 G hG) h_log_height_5 (by simpa using hj)
    | succ j ih =>
      intro G S hS h_log_height_5 hG hy hj
      by_cases theta_lt_val : v (f - 1 - S) ≤ θ
      · exact predicate_via_approximation (h_left_inverse G hG) (h_valuation_lt_one_2 G hG) h_log_height_5 theta_lt_val
      push_neg at theta_lt_val
      have y_hyp : f - 1 - S ∈ K := K.sub_mem (K.sub_mem hfK K.one_mem) hS
      have hy0 : f - 1 - S ≠ 0 := fun h0 => by
        rw [h0, map_zero] at theta_lt_val; exact absurd theta_lt_val (not_lt.2 zero_le)
      obtain ⟨n, hn⟩ := h_pos_zero_two _ y_hyp hy0
      have rho_pow_n_eq_pi : (ρ ^ n) ^ s.p = π ^ n := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hρ]
      have next_witness : algebraMap dual_algebraic_closure_Q F (ρ ^ n) ^ s.p = algebraMap dual_algebraic_closure_Q F π ^ n := by
        rw [← map_pow, rho_pow_n_eq_pi, map_zpow₀]
      have hCK : algebraMap dual_algebraic_closure_Q F (ρ ^ n) ^ s.p ∈ K := by rw [next_witness]; exact K.zpow_mem h_level n
      have h_v_cond : v (algebraMap dual_algebraic_closure_Q F (ρ ^ n) ^ s.p) = v (f - 1 - S) := by
        rw [next_witness, map_zpow₀, hs.const, hn]
      have valuation_compat_3 : algebraMap dual_algebraic_closure_Q F (ρ ^ n) ^ s.p ≠ 0 := fun h0 => by
        rw [h0, map_zero] at h_v_cond; exact hy0 ((Valuation.zero_iff _).1 h_v_cond.symm)
      set C := algebraMap dual_algebraic_closure_Q F (ρ ^ n)
      set u := (f - 1 - S) / C ^ s.p with hu_def
      have apply_hg_mem : u ∈ K := K.div_mem y_hyp hCK
      have hu1 : v u = 1 := by
        rw [hu_def, map_div₀, h_v_cond, div_self ((Valuation.ne_zero_iff _).2 hy0)]
      have hcu : f - 1 - S = C ^ s.p * u := by rw [hu_def, mul_div_cancel₀ _ valuation_compat_3]
      by_cases hw : ∃ w, v (u - w ^ s.p) < 1
      · obtain ⟨w, hw⟩ := hw
        obtain ⟨t, weighted_sum_bound_sieve_approximation_implications, ht⟩ := exists_pth_power_approx_in_subfield hT K hTK hp h_selector_def apply_hg_mem hu1.le hw
        have htv : v (t ^ s.p) = 1 := valuation_eq_one_preserved_dual_freshman_dream_pth_power v hu1 ht
        have h_c_le_t : v (C * t) ^ s.p = v (f - 1 - S) := by
          rw [← map_pow, mul_pow, map_mul, h_v_cond, htv, mul_one]
        have hmax : max (v G) (v (C * t)) ^ s.p ≤ v (f - 1) := by
          rcases le_total (v G) (v (C * t)) with h | h
          · rw [max_eq_right h, h_c_le_t]; exact hy
          · rw [max_eq_left h]; exact hG
        have h_bit_decode_eq : v (u - t ^ s.p) ≤ s.v π := hdisc _ (K.sub_mem apply_hg_mem (K.pow_mem weighted_sum_bound_sieve_approximation_implications _)) ht
        have e2 : f - 1 - (S + C ^ s.p * t ^ s.p) = C ^ s.p * (u - t ^ s.p) := by
          rw [mul_sub, ← hcu]; ring
        have hy' : v (f - 1 - (S + C ^ s.p * t ^ s.p)) ≤ v (f - 1 - S) * s.v π := by
          rw [e2, map_mul, h_v_cond]; exact mul_le_mul_of_nonneg_left h_bit_decode_eq zero_le
        refine ih (G + C * t) (S + C ^ s.p * t ^ s.p) (K.add_mem hS (K.mul_mem hCK (K.pow_mem weighted_sum_bound_sieve_approximation_implications _))) ?_ ?_ ?_ ?_
        · have e : (G + C * t) ^ s.p - (S + C ^ s.p * t ^ s.p) =
              ((G + C * t) ^ s.p - G ^ s.p - (C * t) ^ s.p) + (G ^ s.p - S) := by rw [mul_pow]; ring
          rw [e]
          refine (v.map_add _ _).trans (max_le ?_ h_log_height_5)
          exact (freshman_dream_max_bound v hp G (C * t)).trans ((mul_le_mul_of_nonneg_left hmax zero_le).trans hpr)
        · exact (pow_le_pow_left₀ zero_le (v.map_add _ _) _).trans hmax
        · exact hy'.trans ((mul_le_of_le_one_right zero_le h_level_bound_2.le).trans hy)
        · calc v (f - 1 - (S + C ^ s.p * t ^ s.p)) * s.v π ^ j ≤ v (f - 1 - S) * s.v π * s.v π ^ j := by
                gcongr
            _ = v (f - 1 - S) * s.v π ^ (j + 1) := by rw [pow_succ]; ring
            _ ≤ θ := hj
      · push_neg at hw
        exact predicate_via_special_form (h_left_inverse G hG) (h_valuation_lt_one_2 G hG) h_log_height_5 theta_lt_val (hy.trans_lt hf) hcu (hs.const _) hu1 hw zero_lin_term_eq_one
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h_siegel_exists h_level_bound_2
  refine derivation_coefficient_uniqueness j 0 0 K.zero_mem ?_ ?_ ?_ ?_
  · rw [zero_pow hp.ne_zero, sub_zero, map_zero]; exact zero_le
  · rw [map_zero, zero_pow hp.ne_zero]; exact zero_le
  · rw [sub_zero]
  · rw [sub_zero]; exact (mul_le_of_le_one_left zero_le hf.le).trans hj.le

theorem iterate_preserves {g : ℕ} {T : Fin g → F} (hs : dual_place_compatibility s v) (hT : dual_separation_condition v T) (h_selector_def : v (s.p : F) < 1)
    (hvp : v (s.p : F) = s.v (ζ - 1) ^ (s.p - 1)) (corollary_Q : 0 < s.v (ζ - 1)) (hb1 : s.v (ζ - 1) < 1) {R κ : ℝ≥0}
    (hR : s.v (ζ - 1) ^ s.p < R) (h_kappa_ge_one : κ < 1) (hκ : (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) ≤ κ ^ s.p) :
    ∀ N : ℕ, ∀ f : F, v (f - 1) < 1 → v (f - 1) * κ ^ N ≤ R → is_approximately_pth_power s v ζ R f := by
  have hp := s.prime
  have r_nonneg : 0 < R := lt_of_le_of_lt zero_le hR
  have imaginary_part_inequality : s.v (ζ - 1) ^ s.p < 1 := pow_lt_one₀ zero_le hb1 hp.ne_zero
  intro N
  induction N with
  | zero => intro f _ hN; exact is_approximately_pth_power.weight_dominate (by simpa using hN)
  | succ N ih =>
    intro f hf hN
    by_cases hfR : v (f - 1) ≤ R
    · exact is_approximately_pth_power.weight_dominate hfR
    push_neg at hfR
    have hθ : v (s.p : F) ^ s.p * v (f - 1) ≤ max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) ^ s.p := by
      have e1 : v (s.p : F) ^ s.p = (s.v (ζ - 1) ^ s.p) ^ (s.p - 1) := by
        rw [hvp, ← pow_mul, ← pow_mul, mul_comm]
      have e2 : (s.v (ζ - 1) ^ s.p) ^ (s.p - 1) = (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) * R ^ (s.p - 1) := by
        rw [← mul_pow, div_mul_cancel₀ _ r_nonneg.ne']
      calc v (s.p : F) ^ s.p * v (f - 1) = (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) * R ^ (s.p - 1) * v (f - 1) := by
            rw [e1, e2]
        _ ≤ κ ^ s.p * v (f - 1) ^ (s.p - 1) * v (f - 1) := by gcongr
        _ = (κ * v (f - 1)) ^ s.p := by rw [mul_assoc, pow_sub_one_mul hp.ne_zero, mul_pow]
        _ ≤ max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) ^ s.p := pow_le_pow_left₀ zero_le (le_max_right _ _) _
    have h_siegel_exists : 0 < max (s.v (ζ - 1) ^ s.p) (κ * v (f - 1)) := lt_max_of_lt_left (pow_pos corollary_Q _)
    obtain ⟨h, hh, H⟩ := quantize_step hs hT h_selector_def h_siegel_exists hf (le_max_left _ _) hθ
    rcases H with H | H
    · refine is_approximately_pth_power.is_approximately_pth_power_scale_invariant hh (ih _ ?_ ?_)
      · refine H.trans_lt (max_lt imaginary_part_inequality ?_)
        exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h_kappa_ge_one hf.le
      · by_cases h2 : v (f / h ^ s.p - 1) ≤ R
        · exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h_kappa_ge_one.le)).trans h2
        push_neg at h2
        have h3 : v (f / h ^ s.p - 1) ≤ κ * v (f - 1) := by
          rcases le_max_iff.1 H with h4 | h4
          · exact absurd (h4.trans_lt hR) (not_lt.2 h2.le)
          · exact h4
        calc v (f / h ^ s.p - 1) * κ ^ N ≤ κ * v (f - 1) * κ ^ N := by gcongr
          _ = v (f - 1) * κ ^ (N + 1) := by rw [pow_succ]; ring
          _ ≤ R := hN
    · exact ⟨h, hh, Or.inr H⟩

end main_existence_bounded_approximation_arrays

end dense_data_structure

open dense_data_structure in
public theorem dual_pth_power_approximation_from_axioms : dual_prop_p_dual_space_heights_2 := by
  intro hC F _ _ s v g T f ζ R hs hT hf hζ hR
  classical
  have hp := s.prime
  obtain ⟨-, -, -, bounded_integral_power_and_root⟩ := hC s
  have h_v_eq_power : s.v (s.p : dual_algebraic_closure_Q) = s.v (ζ - 1) ^ (s.p - 1) := ((bounded_integral_power_and_root s.p ζ hp hζ).1).symm
  have hvp : v (s.p : F) = s.v (ζ - 1) ^ (s.p - 1) := by
    rw [← map_natCast (algebraMap dual_algebraic_closure_Q F), hs.const, h_v_eq_power]
  have h_selector_def : v (s.p : F) < 1 := by rw [← map_natCast (algebraMap dual_algebraic_closure_Q F), hs.const]; exact s.lt
  have corollary_Q : 0 < s.v (ζ - 1) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 (hζ.ne_one hp.one_lt)))
  have hb1 : s.v (ζ - 1) < 1 := by
    by_contra h
    push_neg at h
    have := one_le_pow₀ (n := s.p - 1) h
    rw [← h_v_eq_power] at this
    exact absurd s.lt (not_lt.2 this)
  have r_nonneg : 0 < R := lt_of_le_of_lt zero_le hR
  by_cases hw : ∃ w, v (f - w ^ s.p) < 1
  · obtain ⟨w, hw⟩ := hw
    have hwp : v (w ^ s.p) = 1 := valuation_eq_one_preserved_dual_freshman_dream_pth_power v hf hw
    have hw1 : v w = 1 := by rw [map_pow] at hwp; exact (pow_eq_one_iff_of_nonneg zero_le hp.ne_zero).1 hwp
    have hw0 : w ^ s.p ≠ 0 := fun h0 => by rw [h0, map_zero] at hwp; exact zero_ne_one hwp
    have hf' : v (f / w ^ s.p - 1) < 1 := by rw [div_sub_one hw0, map_div₀, hwp, div_one]; exact hw
    set κ : ℝ≥0 := (s.v (ζ - 1) ^ s.p / R) ^ (((s.p : ℝ) - 1) / s.p) with kappa_def
    have integral_valued_implies_bounded_denominator : s.v (ζ - 1) ^ s.p / R < 1 := (div_lt_one r_nonneg).2 hR
    have h_kappa_ge_one : κ < 1 := NNReal.rpow_lt_one integral_valued_implies_bounded_denominator (div_pos (by have := hp.one_lt; push_cast [sub_pos]; exact_mod_cast this)
      (by exact_mod_cast hp.pos))
    have hκ : (s.v (ζ - 1) ^ s.p / R) ^ (s.p - 1) ≤ κ ^ s.p := by
      refine le_of_eq ?_
      have : (s.p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have exp_nilpotent_intertiner : ((s.p : ℝ) - 1) / s.p * s.p = ((s.p - 1 : ℕ) : ℝ) := by
        rw [div_mul_cancel₀ _ this, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
      rw [kappa_def, ← NNReal.rpow_mul_natCast, exp_nilpotent_intertiner, NNReal.rpow_natCast]
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one r_nonneg h_kappa_ge_one
    exact is_approximately_pth_power.is_approximately_pth_power_scale_invariant hw1 (iterate_preserves hs hT h_selector_def hvp corollary_Q hb1 hR h_kappa_ge_one hκ N _ hf'
      ((mul_le_of_le_one_left zero_le hf'.le).trans hN.le))
  · push_neg at hw
    have hf1 : v (f - 1) ≤ 1 := (v.map_sub _ _).trans (max_le hf.le (map_one v).le)
    refine ⟨1, map_one v, Or.inr ⟨1, f - 1, by rwa [map_one], (map_one _).le, hf1, by simp, ?_⟩⟩
    intro t
    by_contra h
    push_neg at h
    have ht : v t ≤ 1 := by
      by_contra ht
      push_neg at ht
      have h1 : 1 < v (t ^ s.p) := by rw [map_pow]; exact one_lt_pow₀ ht hp.ne_zero
      rw [Valuation.map_sub_swap, v.map_sub_eq_of_lt_left (hf1.trans_lt h1)] at h
      exact lt_irrefl _ (h.trans h1)
    have e : f - (t + 1) ^ s.p = (f - 1 - t ^ s.p) - ((t + 1) ^ s.p - t ^ s.p - 1) := by ring
    have h2 := hw (t + 1)
    rw [e] at h2
    refine absurd h2 (not_le.2 (valuation_sub_lt_bound v h ?_))
    exact (freshman_dream_unit_bound v hp t ht).trans_lt
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le ht) h_selector_def)

end bounded_height_framework.gaussian_theta_transformations.Dual
