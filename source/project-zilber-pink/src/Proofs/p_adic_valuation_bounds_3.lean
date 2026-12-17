import Mathlib
import Proofs.gl_modular_reduction

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_proximity
open Matrix NumberField
open E (vector_field_and_frame_conditions valuation_det_bounds)
open lie_adjugation_intertwining (is_integer_matrix_integer_matrix_properties toroidal_decomposition_data paired_relation_structure orthogonal_idempotent_decomposition_spectral_decomposition_core scaled_integrality irreducible_set_property)
open W (irreducibility_and_nonzero)

theorem zero_count_monotone_in_c {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {c c' : ℕ} {h : vec_2 n K}
    (hc : c ≤ c') (hz : bounded_representation_data L c h) : bounded_representation_data L c' h := by
  unfold bounded_representation_data at *
  rw [eq_top_iff, ← hz]
  exact biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩

theorem submodule_degree_bound {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] {T : Submodule K (vec_2 n K)} (R : weight_space_structure L T) :
    R.m ≤ n := by
  have li : LinearIndependent K R.z := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrArg (R.π i).mulVecLin hg
    rw [map_sum, map_zero] at h1
    simp only [map_smul, Matrix.mulVecLin_apply] at h1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(R.existence_of_commuting_projection j).2.2.1 i (Ne.symm hj), smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), (R.existence_of_commuting_projection i).2.1] at h1
    exact (smul_eq_zero.1 h1).resolve_right (R.existence_of_commuting_projection i).1
  have := li.fintype_card_le_finrank
  simpa using this

theorem finset_prop_card_le_two (s : Finset Prop) : s.card ≤ 2 := by
  classical
  have : s ⊆ {True, False} := fun p _ => by
    rcases Classical.propComplete p with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

theorem nat_is_integral_weight_decomposition_proximity (m : ℕ) : IsIntegral ℤ (m : ℂ) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ ℂ (m : ℤ)))

theorem real_power_inequalities {l r : ℝ} (l1 : 1 < l) (height_zero_real : 0 < r) {c k : ℕ} (c2 : 2 ≤ c) (hk : 1 ≤ k)
    (hK : r ^ (2 * c ^ 2) * l ^ k ≤ 1) {a : ℕ} (ha : a = max 1 (k / (4 * c ^ 2))) :
    r * l ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l ^ a ≤ 1 ∧ 0 < a ∧ a ≤ k ∧ k < 4 * c ^ 2 * (a + 1) := by
  have m0 : 0 < 4 * c ^ 2 := by positivity
  have hdm := Nat.div_add_mod k (4 * c ^ 2)
  have infimum_related_value := Nat.mod_lt k m0
  have sum_bounded_by_next_growth := Nat.div_le_self k (4 * c ^ 2)
  have a1 : 1 ≤ a := by rw [ha]; exact le_max_left _ _
  have ack_monotone_add : a ≤ k := by rw [ha]; exact max_le hk sum_bounded_by_next_growth
  have ta : k / (4 * c ^ 2) ≤ a := by rw [ha]; exact le_max_right _ _
  have preserves_mem : k < 4 * c ^ 2 * (a + 1) := by
    have : 4 * c ^ 2 * (k / (4 * c ^ 2)) ≤ 4 * c ^ 2 * a := Nat.mul_le_mul_left _ ta
    nlinarith
  have key : 2 * c ^ 2 * (2 * a - 2) < k := by
    rcases Nat.eq_zero_or_pos (k / (4 * c ^ 2)) with h0 | h0
    · have : a = 1 := by rw [ha, h0]; rfl
      subst this; simp; omega
    · have e : a = k / (4 * c ^ 2) := by rw [ha]; exact max_eq_right h0
      have hx : 2 * a - 2 + 2 = 2 * a := by omega
      have h5 : 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 4 * c ^ 2 * a := by
        calc 2 * c ^ 2 * (2 * a - 2) + 4 * c ^ 2 = 2 * c ^ 2 * (2 * a - 2 + 2) := by ring
          _ = 2 * c ^ 2 * (2 * a) := by rw [hx]
          _ = 4 * c ^ 2 * a := by ring
      rw [← e] at hdm
      omega
  have span_of_algebra_map_image : (1 : ℝ) < l ^ k := one_lt_pow₀ l1 (by omega)
  have ad_scaling_real_extended : 0 < r ^ (2 * c ^ 2) := pow_pos height_zero_real _
  have r1 : r < 1 := by
    by_contra h
    have : 1 ≤ r ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    nlinarith
  refine ⟨?_, ?_, a1, ack_monotone_add, preserves_mem⟩
  · by_contra h
    have h2 : 1 ≤ (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) := one_le_pow₀ (not_lt.1 h)
    have h3 : l ^ (2 * c ^ 2 * (2 * a - 2)) < l ^ k := pow_lt_pow_right₀ l1 key
    have e : (r * l ^ (2 * a - 2)) ^ (2 * c ^ 2) = r ^ (2 * c ^ 2) * l ^ (2 * c ^ 2 * (2 * a - 2)) := by
      rw [mul_pow, ← pow_mul, mul_comm (2 * a - 2)]
    rw [e] at h2
    nlinarith [mul_lt_mul_of_pos_left h3 ad_scaling_real_extended]
  · have hc3 : 2 * c ^ 2 ≤ c ^ 3 := by
      calc 2 * c ^ 2 ≤ c * c ^ 2 := Nat.mul_le_mul_right _ c2
        _ = c ^ 3 := by ring
    have h4 : r ^ c ^ 3 ≤ r ^ (2 * c ^ 2) := pow_le_pow_of_le_one height_zero_real.le r1.le hc3
    have h5 : l ^ a ≤ l ^ k := pow_le_pow_right₀ l1.le ack_monotone_add
    calc r ^ c ^ 3 * l ^ a ≤ r ^ (2 * c ^ 2) * l ^ k := mul_le_mul h4 h5 (by positivity) ad_scaling_real_extended.le
      _ ≤ 1 := hK

theorem p_adic_val_equals_norm {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) (m : ℕ) : v.ν (m : ℂ) = ‖(m : ℚ_[l])‖ := by
  rw [← v.nm, map_natCast v.κ]

theorem p_adic_val_coprime_is_one {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) {m : ℕ} (h : ¬ l ∣ m) : v.ν (m : ℂ) = 1 := by
  rw [p_adic_val_equals_norm, show (m : ℚ_[l]) = ((m : ℚ) : ℚ_[l]) from (Rat.cast_natCast m).symm,
    Padic.eq_padicNorm, (padicNorm.nat_eq_one_iff m).2 h]
  simp

theorem inverse_vanishes_iff_factorization {l : ℕ} [Fact l.Prime] (v : transcendental_witness l) {q : ℕ} (hq : q ≠ 0) :
    (v.ν (q : ℂ))⁻¹ = (l : ℝ) ^ (q.factorization l) := by
  rw [p_adic_val_equals_norm, show (q : ℚ_[l]) = ((q : ℚ) : ℚ_[l]) from (Rat.cast_natCast q).symm,
    Padic.eq_padicNorm, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), padicValRat.of_nat,
    ← Nat.factorization_def q Fact.out]
  push_cast
  rw [_root_.zpow_neg, inv_inv, zpow_natCast]

theorem no_common_prime_divisor_weight_decomposition_proximity {D D' : data_bundle_almost_complex_lattice_automorphic} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | scaled_integrality ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_l_bound : l ∣ Q) (h_mem_cast : l ∣ N) : False := by
  obtain ⟨⟨hpos, j, hj⟩, exists_orthogonal_nilpotent_element⟩ := hN
  obtain ⟨N', rfl⟩ := h_mem_cast
  obtain ⟨Q', rfl⟩ := h_l_bound
  have hN' : 0 < N' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have hmem : scaled_integrality ψ (l * Q') N' := ⟨hN', j + 1, fun a b => by
    have h := hj a b
    have e : (((N' * (l * Q') ^ (j + 1) : ℕ) : ℂ) • ψ) a b =
        (Q' : ℂ) * ((((l * N') * (l * Q') ^ j : ℕ) : ℂ) • ψ) a b := by
      simp only [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]
    exact (nat_is_integral_weight_decomposition_proximity Q').mul h⟩
  have h1 : l * N' ≤ N' := exists_orthogonal_nilpotent_element hmem
  have h2 : 2 * N' ≤ l * N' := Nat.mul_le_mul_right _ hl.two_le
  linarith

theorem integrality_gap_at_prime {D D' : data_bundle_almost_complex_lattice_automorphic} {ψ : Matrix (Fin D'.n) (Fin D.n) ℂ} {Q N : ℕ} (hN : IsLeast {N | scaled_integrality ψ Q N} N)
    {l : ℕ} (hl : l.Prime) (h_l_bound : ¬ l ∣ Q) (hA : 1 ≤ N.factorization l) :
    ∃ (m : ℕ) (a : Fin D'.n) (b : Fin D.n), ¬ l ∣ m ∧
      IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1 + 1) * ((m : ℂ) * ψ a b)) ∧
      ¬ IsIntegral ℤ ((l : ℂ) ^ (N.factorization l - 1) * ((m : ℂ) * ψ a b)) := by
  obtain ⟨⟨hpos, j, hj⟩, exists_orthogonal_nilpotent_element⟩ := hN
  have hNM : l ^ N.factorization l * (N / l ^ N.factorization l) = N := Nat.ordProj_mul_ordCompl_eq_self N l
  have w_bound : ¬ l ∣ N / l ^ N.factorization l := Nat.not_dvd_ordCompl hl hpos.ne'
  generalize N / l ^ N.factorization l = M at hNM w_bound
  generalize normalized_cross_term : N.factorization l = A at hNM hA ⊢
  have omega1_relation : 0 < M := Nat.pos_of_ne_zero (by rintro h0; rw [h0, mul_zero] at hNM; omega)
  have hll : l * l ^ (A - 1) = l ^ A := by rw [← pow_succ']; congr 1; omega
  have hlt : l ^ (A - 1) * M < N := by
    rw [← hNM, ← hll, mul_assoc]
    have : 0 < l ^ (A - 1) * M := Nat.mul_pos (pow_pos hl.pos _) omega1_relation
    nlinarith [hl.two_le]
  have hnot : ¬ ∀ a, is_integer_matrix_integer_matrix_properties ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a) := fun h =>
    absurd (exists_orthogonal_nilpotent_element ⟨Nat.mul_pos (pow_pos hl.pos _) omega1_relation, j, h⟩) (not_le.2 hlt)
  obtain ⟨a, ha⟩ := not_forall.1 hnot
  obtain ⟨b, hb⟩ := not_forall.1 ha
  refine ⟨M * Q ^ j, a, b, fun h => ?_, ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul hl).1 h with h | h
    · exact w_bound h
    · exact h_l_bound (hl.dvd_of_dvd_pow h)
  · have h0 := hj a b
    have e : (((N * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1 + 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Nat.sub_add_cancel hA, Matrix.smul_apply, smul_eq_mul, ← hNM]; push_cast; ring
    rw [← e]; exact h0
  · intro h0
    have hb' : ¬ IsIntegral ℤ ((((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b) := hb
    apply hb'
    have e : (((l ^ (A - 1) * M * Q ^ j : ℕ) : ℂ) • ψ) a b = (l : ℂ) ^ (A - 1) * (((M * Q ^ j : ℕ) : ℂ) * ψ a b) := by
      rw [Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [e]; exact h0

theorem minpoly_degree_bound_by_join_rank {L L' : vector_field_and_frame_conditions} (hL : FiniteDimensional ℚ L) (hL' : FiniteDimensional ℚ L') {c : ℕ}
    (hc : Module.finrank ℚ ↥(L ⊔ L') ≤ c) {z : ℂ} (hz : z ∈ L) : (minpoly ℚ z).natDegree ≤ c := by
  have hz' : z ∈ L ⊔ L' := (le_sup_left : L ≤ L ⊔ L') hz
  calc (minpoly ℚ z).natDegree = (minpoly ℚ (⟨z, hz'⟩ : ↥(L ⊔ L'))).natDegree := by
        rw [IntermediateField.minpoly_eq]
    _ ≤ Module.finrank ℚ ↥(L ⊔ L') := minpoly.natDegree_le _
    _ ≤ c := hc

theorem prod_prime_powers_eq_n {n : ℕ} (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have := Nat.prod_factorization_pow_eq_self hn
  rwa [Finsupp.prod, Nat.support_factorization] at this

theorem subset_prime_power_divides {q : ℕ} (hq : q ≠ 0) (S : Finset ℕ) : ∏ p ∈ S, p ^ q.factorization p ∣ q := by
  classical
  calc ∏ p ∈ S, p ^ q.factorization p ∣ ∏ p ∈ S ∪ q.primeFactors, p ^ q.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
        refine (Finset.prod_subset Finset.subset_union_right fun x _ hx => ?_).symm
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hx
        simp [hx]
    _ = q := prod_prime_powers_eq_n hq

theorem factorization_bound_inequality {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset ℕ) (a : ℕ → ℕ) (hS : S ⊆ N.primeFactors)
    (h1 : ∀ p ∈ N.primeFactors, p ∉ S → N.factorization p ≤ u * q.factorization p)
    (h2 : ∀ p ∈ S, N.factorization p ≤ u * q.factorization p + w * a p) :
    N ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
  classical
  calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := (prod_prime_powers_eq_n hN).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p ^ q.factorization p) ^ u * (if p ∈ S then (p ^ a p) ^ w else 1)) := by
        refine Finset.prod_le_prod' fun p hp => ?_
        have l1 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
        split_ifs with hpS
        · rw [← pow_mul, ← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right l1 (by have := h2 p hpS; linarith [mul_comm (q.factorization p) u, mul_comm (a p) w])
        · rw [mul_one, ← pow_mul]
          exact Nat.pow_le_pow_right l1 (by have := h1 p hp hpS; linarith [mul_comm (q.factorization p) u])
    _ = (∏ p ∈ N.primeFactors, p ^ q.factorization p) ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_ite_mem, Finset.inter_eq_right.2 hS, Finset.prod_pow]
    _ ≤ q ^ u * (∏ p ∈ S, p ^ a p) ^ w := by
        gcongr
        exact Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (subset_prime_power_divides hq _)

theorem factorization_bound_inequality_subtype {N q u w : ℕ} (hN : N ≠ 0) (hq : q ≠ 0) (S : Finset e7_structure) (a : e7_structure → ℕ)
    (hS : ∀ l ∈ S, l.1 ∣ N) (h1 : ∀ l : e7_structure, l.1 ∣ N → l ∉ S → N.factorization l ≤ u * q.factorization l)
    (h2 : ∀ l ∈ S, N.factorization l ≤ u * q.factorization l + w * a l) :
    N ≤ q ^ u * (∏ l ∈ S, l.1 ^ a l) ^ w := by
  classical
  let e : e7_structure ↪ ℕ := ⟨fun l => l.1, Subtype.val_injective⟩
  let a' : ℕ → ℕ := fun p => if h : p.Prime then a ⟨p, h⟩ else 0
  have ha' : ∀ l : e7_structure, a' l.1 = a l := fun l => by dsimp only [a']; rw [dif_pos l.2]; rfl
  have H_product_rule : ∏ l ∈ S, l.1 ^ a l = ∏ p ∈ S.map e, p ^ a' p := by
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun l _ => by rw [← ha' l]; rfl
  rw [H_product_rule]
  refine factorization_bound_inequality hN hq (S.map e) a' (fun p hp => ?_) (fun p hp hpS => ?_) (fun p hp => ?_)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    exact Nat.mem_primeFactors.2 ⟨l.2, hS l hl, hN⟩
  · have hpr := Nat.prime_of_mem_primeFactors hp
    refine h1 ⟨p, hpr⟩ (Nat.dvd_of_mem_primeFactors hp) fun hl => hpS ?_
    exact Finset.mem_map.2 ⟨⟨p, hpr⟩, hl, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_map.1 hp
    have := h2 l hl
    rw [show e l = l.1 from rfl, ha' l]
    exact this

theorem pigeonhole_product_bound_weight_decomposition_proximity {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (w : α → ℕ) (hS : S.Nonempty) :
    ∃ t ∈ S.image g, ∏ x ∈ S, w x ≤ (∏ x ∈ S with g x = t, w x) ^ (S.image g).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx)]
  obtain ⟨t, ht, hmax⟩ := (S.image g).exists_max_image (fun t => ∏ x ∈ S with g x = t, w x) (hS.image g)
  exact ⟨t, ht, Finset.prod_le_pow_card _ _ _ hmax⟩


theorem opaque_main_result_with_ranking_and_interpolation (polynomial_closure_properties_holds : ranking_property) (h_prime_existence : uniform_bounded_prime_existence) (hF : commuting_set_cardinality_bound) : N_bound_property := by
  intro D D'
  obtain ⟨c₀, hc₀⟩ := polynomial_closure_properties_holds D.n D'.n
  refine ⟨max c₀ 2, fun c hc => ?_⟩
  have c2 : 2 ≤ c := le_of_max_le_right hc
  obtain ⟨C, hC⟩ := hc₀ c (le_of_max_le_left hc)
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ, T' = (2 * c + 1) ^ D.n * ((2 * c + 1) ^ D.n * (D.n * (D.n * ((2 * c + 1) ^ D.n * 2)))) :=
    ⟨_, rfl⟩
  refine ⟨2 * c * C + 8 * c ^ 2 * T', fun i q s => ?_⟩
  classical
  beta_reduce
  have hq : 0 < q := s.scaling_factor_existence.1.pt.2.1
  have hN : IsLeast {N | scaled_integrality i.ψ (i.p * i.p') N} i.N := s.hy.2.2.2.2.2.2.2.2
  have valuation_bound_submodule_2 : i.N ≠ 0 := hN.1.1.ne'
  have spectral_diophantine_witness : FiniteDimensional ℚ s.L := s.scaling_factor_existence.1.pt.2.2.1
  have morphism_divisibility : FiniteDimensional ℚ s.L' := s.scaling_factor_existence.2.1.pt.2.2.1
  have total_coeff_degree : Module.finrank ℚ ↥(s.L ⊔ s.L') ≤ c := s.scaling_factor_existence.2.2
  have h_row_update_smooth : ∀ a b, i.ψ a b ∈ s.L := fun a b => (inf_le_left : s.L ⊓ i.F ≤ s.L) (s.fl.2.2.2.2.1 a b)
  obtain ⟨h_not_in_torsion, -, h_det_nat_abs, mu_exp_bound, -⟩ := s.determinant_nat_abs.1.mu
  let growth_param_conditions : Finset e7_structure := (i.N.primeFactors.subtype Nat.Prime).filter
    (fun l => 2 * c * C * q.factorization l < i.N.factorization l)
  have key : ∀ l : e7_structure, ∃ (v : transcendental_witness l) (h x E F hw : vec_2 D.n ℂ) (B : Prop) (r : ℝ) (a : ℕ), l ∈ growth_param_conditions →
      (transpose_relation D.L ℂ).det ≠ 0 ∧ auxiliary_element_data s.R (cons_bit i.hecke_witness) c i.e s.μ h x E F hw B ∧
      (¬ l.1 ∣ i.p * i.p' ∧ 0 < a ∧ l.1 ^ a ∣ i.N ∧ 0 < r ∧ r * l.1 ^ (2 * a - 2) < 1 ∧ r ^ c ^ 3 * l.1 ^ a ≤ 1 ∧
        shift_le_x D.L v.toVal (cons_bit i.𝔱) c i.e i.ψ h hw r) ∧
      i.N.factorization l ≤ 2 * c * C * q.factorization l + 8 * c ^ 2 * a := by
    intro l
    by_cases hl : l ∈ growth_param_conditions
    swap
    · exact ⟨(h_prime_existence l).1.some, 0, 0, 0, 0, 0, True, 0, 0, fun h => absurd h hl⟩
    obtain ⟨l_ne_one, linear_le_tower⟩ := Finset.mem_filter.1 hl
    have h_mem_cast : l.1 ∣ i.N := Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 l_ne_one)
    have hA : 1 ≤ i.N.factorization l := by omega
    have hcop : ¬ l.1 ∣ i.p * i.p' := fun h => no_common_prime_divisor_weight_decomposition_proximity hN l.2 h h_mem_cast
    obtain ⟨m, j, k, hm, hint, h_is_integral_12⟩ := integrality_gap_at_prime hN l.2 hcop hA
    have hz : ((m : ℂ) * i.ψ j k) ∈ s.L := mul_mem (natCast_mem _ _) (h_row_update_smooth j k)
    obtain ⟨v, boolean_component_weight⟩ := (h_prime_existence l).2.2 c (i.N.factorization l - 1) _ (minpoly_degree_bound_by_join_rank spectral_diophantine_witness morphism_divisibility total_coeff_degree hz) hint h_is_integral_12
    rw [map_mul, p_adic_val_coprime_is_one v hm, one_mul, Nat.sub_add_cancel hA] at boolean_component_weight
    have hpd := s.pd v.toVal (by have := p_adic_val_coprime_is_one v hcop; simpa using this)
    have hb : (v.toVal.ν (q : ℂ))⁻¹ = (l.1 : ℝ) ^ q.factorization l := inverse_vanishes_iff_factorization v hq.ne'
    have differentiability_of_matrix_determinant : (transpose_relation D.L ℂ).det ≠ 0 := fun h0 => by
      have := hpd.ok.1.2
      rw [h0, mul_zero, map_zero, mul_zero] at this
      linarith
    have l1 : (1 : ℝ) < l.1 := by exact_mod_cast l.2.one_lt
    have h_pos_pow : 0 ≤ v.ν (i.ψ j k) := AbsoluteValue.nonneg _ _
    have g_inverse_lipschitz : (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) = (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
      rw [← pow_mul, ← pow_mul]; ring_nf
    have h_det_norm_lower_bound : ((v.toVal.ν (q : ℂ))⁻¹) ^ C < v.toVal.ν (i.ψ j k) := by
      rw [hb]
      by_contra hh
      have h1 : v.ν (i.ψ j k) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ h_pos_pow (not_lt.1 hh) _
      rw [g_inverse_lipschitz] at h1
      have h2 : (l.1 : ℝ) ^ (2 * c * C * q.factorization l) < (l.1 : ℝ) ^ i.N.factorization l := pow_lt_pow_right₀ l1 linear_le_tower
      linarith
    have hP := hC D.L D'.L ℂ (cons_bit i.𝔱) (cons_bit i.hecke_witness) s.R s.R' v.toVal _ i.e i.e' i.ψ hpd
    beta_reduce at hP
    obtain ⟨h, x, E, F, hw, B, r, htp, hr0, hr, hat⟩ := hP s.μ h_not_in_torsion h_det_nat_abs mu_exp_bound j k h_det_norm_lower_bound
    rw [hb] at hr
    have hK : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) ≤ 1 := by
      have norm_inv_two_real_le_one : 0 ≤ r ^ (2 * c ^ 2) := by positivity
      have hpos : 0 < (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by positivity
      have eventually_property_c_at_top : (l.1 : ℝ) ^ i.N.factorization l = (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        rw [← pow_add]; congr 1; omega
      have e1 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) ≤ (((l.1 : ℝ) ^ q.factorization l) ^ C) ^ (2 * c) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0.le _) h_pos_pow) hr _
      have e2 : (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) = r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := by
        rw [mul_pow, ← pow_mul]; ring_nf
      have reduction_coordinate_height_dichotomy : r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ (i.N.factorization l - 2 * c * C * q.factorization l) *
          (l.1 : ℝ) ^ (2 * c * C * q.factorization l) ≤ 1 * (l.1 : ℝ) ^ (2 * c * C * q.factorization l) := by
        calc _ = r ^ (2 * c ^ 2) * (l.1 : ℝ) ^ i.N.factorization l := by rw [eventually_property_c_at_top, mul_assoc]
          _ ≤ r ^ (2 * c ^ 2) * v.ν (i.ψ j k) ^ (2 * c) := mul_le_mul_of_nonneg_left boolean_component_weight norm_inv_two_real_le_one
          _ = (r ^ c * v.ν (i.ψ j k)) ^ (2 * c) := e2.symm
          _ ≤ _ := e1
          _ = _ := by rw [g_inverse_lipschitz, one_mul]
      exact le_of_mul_le_mul_right reduction_coordinate_height_dichotomy hpos
    obtain ⟨c1, abs_le_one_cases, a0, ack_monotone_add, preserves_mem⟩ := real_power_inequalities l1 hr0 c2 (by omega) hK rfl
    refine ⟨v, h, x, E, F, hw, B, r, _, fun _ => ⟨differentiability_of_matrix_determinant, htp, ⟨hcop, a0, ?_, hr0, c1, abs_le_one_cases, hat⟩, ?_⟩⟩
    · exact (Nat.pow_dvd_pow l.1 (ack_monotone_add.trans (Nat.sub_le _ _))).trans (Nat.ordProj_dvd i.N l.1)
    · have a1 : 4 * c ^ 2 * 1 ≤ 4 * c ^ 2 * max 1 ((i.N.factorization l - 2 * c * C * q.factorization l) / (4 * c ^ 2)) :=
        Nat.mul_le_mul_left _ a0
      have hsub : i.N.factorization l - 2 * c * C * q.factorization l + 2 * c * C * q.factorization l =
          i.N.factorization l := by omega
      nlinarith
  choose v h x E F hw B r a hs using key
  let ty : e7_structure → vec_2 D.n ℂ × vec_2 D.n ℂ × vec_2 D.n ℂ × vec_2 D.n ℂ × vec_2 D.n ℂ × Prop :=
    fun l => (h l, x l, E l, F l, hw l, B l)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : i.N ≤ q ^ (2 * c * C) * (∏ l ∈ growth_param_conditions, l.1 ^ a l) ^ (8 * c ^ 2) := by
    refine factorization_bound_inequality_subtype valuation_bound_submodule_2 hq.ne' growth_param_conditions a (fun l hl => ?_) (fun l hl hnot => ?_) (fun l hl => (hs l hl).2.2.2)
    · exact Nat.dvd_of_mem_primeFactors (Finset.mem_subtype.1 (Finset.mem_filter.1 hl).1)
    · have l_ne_one : l ∈ i.N.primeFactors.subtype Nat.Prime := Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨l.2, hl, valuation_bound_submodule_2⟩)
      by_contra hh
      exact hnot (Finset.mem_filter.2 ⟨l_ne_one, not_le.1 hh⟩)
  rcases growth_param_conditions.eq_empty_or_nonempty with hB | hB
  · left
    rw [hB, Finset.prod_empty, one_pow, mul_one] at homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure.trans (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
  right
  obtain ⟨t, ht, exists_rho_for_all_f⟩ := pigeonhole_product_bound_weight_decomposition_proximity growth_param_conditions ty (fun l => l.1 ^ a l) hB
  obtain ⟨l₀, hl₀, rfl⟩ := Finset.mem_image.1 ht
  have differentiability_of_matrix_determinant := (hs l₀ hl₀).1
  have hsub : growth_param_conditions.image ty ⊆ growth_param_conditions.image h ×ˢ (growth_param_conditions.image x ×ˢ (growth_param_conditions.image E ×ˢ (growth_param_conditions.image F ×ˢ
      (growth_param_conditions.image hw ×ˢ growth_param_conditions.image B)))) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_product]
    exact ⟨Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl,
      Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl, Finset.mem_image_of_mem _ hl⟩
  have h_f_prop : (growth_param_conditions.image h).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(growth_param_conditions.image h)) differentiability_of_matrix_determinant (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.ty.level_c_preservation.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.span_covers_top _ (hs l hl).2.1.mem.1).1 _ (hs l' hl').2.1.mem.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_nonzero_9 : (growth_param_conditions.image x).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(growth_param_conditions.image x)) differentiability_of_matrix_determinant (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨zero_count_monotone_in_c c2 (hs l hl).2.1.ty.level_c_preservation.2.1, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R.span_covers_top _ (hs l hl).2.1.mem.2.1).1 _ (hs l' hl').2.1.mem.2.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have h_nested_poly_bounded : (growth_param_conditions.image hw).card ≤ (2 * c + 1) ^ D.n := by
    have := hF D.n D.L ℂ c (↑(growth_param_conditions.image hw)) differentiability_of_matrix_determinant (fun y hy => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine ⟨(hs l hl).2.1.w.2.2.2, fun z hz => ?_⟩
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      exact (s.R'.span_covers_top _ (hs l hl).2.1.w.1).1 _ (hs l' hl').2.1.w.1)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have quadratic_fourier_bound : (Finset.univ.image s.R.z).card ≤ D.n :=
    Finset.card_image_le.trans (by simpa using submodule_degree_bound s.R)
  have hFE : (growth_param_conditions.image E).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans quadratic_fourier_bound
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have h_le_hi : (growth_param_conditions.image F).card ≤ D.n := by
    refine (Finset.card_le_card fun y hy => ?_).trans quadratic_fourier_bound
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨j, hj⟩ := (hs l hl).2.1.mem.2.2.2.1
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have hcard : (growth_param_conditions.image ty).card ≤ T' := by
    refine (Finset.card_le_card hsub).trans ?_
    simp only [Finset.card_product]
    rw [hT']
    exact Nat.mul_le_mul h_f_prop (Nat.mul_le_mul h_nonzero_9 (Nat.mul_le_mul hFE (Nat.mul_le_mul h_le_hi
      (Nat.mul_le_mul h_nested_poly_bounded (finset_prop_card_le_two _)))))
  have hmem : ∀ l ∈ growth_param_conditions.filter (fun l => ty l = ty l₀), l ∈ growth_param_conditions ∧ h l = h l₀ ∧ hw l = hw l₀ := fun l hl => by
    obtain ⟨l_ne_one, linear_le_tower⟩ := Finset.mem_filter.1 hl
    simp only [ty, Prod.mk.injEq] at linear_le_tower
    exact ⟨l_ne_one, linear_le_tower.1, linear_le_tower.2.2.2.2.1⟩
  let τ : auxiliary_data_weight_decomposition_proximity s := ⟨h l₀, x l₀, E l₀, F l₀, hw l₀, B l₀, growth_param_conditions.filter (fun l => ty l = ty l₀), a, v, r,
    (hs l₀ hl₀).2.1, fun l hl => by
      obtain ⟨valuation_bound_13, hh, sl2_lower_nonzero⟩ := hmem l hl
      obtain ⟨-, -, ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition, prime_bound_3⟩, -⟩ := hs l valuation_bound_13
      refine ⟨p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable, hecke_Hv_satisfies_condition, ?_⟩
      rw [← hh, ← sl2_lower_nonzero]
      exact prime_bound_3⟩
  refine ⟨τ, ?_⟩
  have hG : 0 < ∏ l ∈ growth_param_conditions.filter (fun l => ty l = ty l₀), l.1 ^ a l :=
    Finset.prod_pos fun l _ => pow_pos l.2.pos _
  show i.N ≤ (q * ∏ l ∈ growth_param_conditions.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ (2 * c * C + 8 * c ^ 2 * T')
  calc i.N ≤ q ^ (2 * c * C) * (∏ l ∈ growth_param_conditions, l.1 ^ a l) ^ (8 * c ^ 2) := homogeneous_poly_eval_bound_galois_valuation_analytic_structure
    _ ≤ q ^ (2 * c * C) * ((∏ l ∈ growth_param_conditions.filter (fun l => ty l = ty l₀), l.1 ^ a l) ^ T') ^ (8 * c ^ 2) := by
        gcongr
        exact exists_rho_for_all_f.trans (Nat.pow_le_pow_right hG hcard)
    _ ≤ _ := by
        rw [← pow_mul, mul_pow]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_add_right _ _))
          (Nat.pow_le_pow_right hG (by rw [Nat.mul_comm T']; exact Nat.le_add_left _ _))

end almost_complex_lattice_automorphic.weight_decomposition_proximity
