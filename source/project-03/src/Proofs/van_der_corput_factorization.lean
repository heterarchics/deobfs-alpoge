module
public import Proofs.bounded_height_diophantine

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Finset

private lemma prime_power_divisor_bound_height_and_lattice_definitions {p d B : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0)
    (hdvd : (p : ℤ) ^ d ∣ x) (hB : x.natAbs ≤ B) : d < B := by
  have h1 : p ^ d ∣ x.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_pow] using this
  have h2 : p ^ d ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) h1
  exact lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (h2.trans hB)

private lemma abs_le_natAbs_le {c : ℤ} {G : ℕ} (h : |c| ≤ G) : c.natAbs ≤ G := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

private lemma product_divisibility_bound_height_and_lattice_definitions {n : ℕ} (c b : Fin n → ℤ) (p e : Fin n → ℕ)
    (hc : ∀ t, c t ≠ 0) (hp : ∀ t, p t ≠ 0) (hb : ∀ t, b t ∣ c t * (p t : ℤ) ^ e t) :
    radical_height_and_lattice_definitions (∏ t, (b t).natAbs) ≤ ∏ t, (c t).natAbs * p t := by
  set M := ∏ t, (c t).natAbs * p t
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun t _ =>
    Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (hc t)) (hp t)
  have hsub : (∏ t, (b t).natAbs).primeFactors ⊆ M.primeFactors := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq ⊢
    obtain ⟨hq, h_fourth_component_3, -⟩ := hq
    refine ⟨hq, ?_, hM⟩
    obtain ⟨t, -, ht⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h_fourth_component_3
    have h1 : q ∣ (c t).natAbs * p t ^ e t := by
      have := Int.natAbs_dvd_natAbs.mpr (hb t)
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
      exact ht.trans this
    have h2 : q ∣ (c t).natAbs * p t := by
      rcases (Nat.Prime.dvd_mul hq).mp h1 with h | h
      · exact h.mul_right _
      · exact (hq.dvd_of_dvd_pow h).mul_left _
    exact h2.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ t))
  have delta_bound_hypothesis : 0 < ∏ q ∈ M.primeFactors, q :=
    Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  unfold radical_height_and_lattice_definitions
  calc ∏ q ∈ (∏ t, (b t).natAbs).primeFactors, q ≤ ∏ q ∈ M.primeFactors, q :=
        Nat.le_of_dvd delta_bound_hypothesis (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) (Nat.prod_primeFactors_dvd M)

private lemma van_der_corput_type_factorization {A : ℕ → ℕ} (hA : sum_zero_bound_property A) {s G P m : ℕ}
    (hm : m ≤ s) (c : Fin (m + 1) → ℤ) (p e : Fin (m + 1) → ℕ) (hc : ∀ t, |c t| ≤ G)
    (hp : ∀ t, p t = 1 ∨ (p t).Prime) (hP : ∀ t, p t ≤ P)
    (kernel_nonzero : ∀ t, c t * (p t : ℤ) ^ e t ≠ 0) (hsum : ∑ t, c t * (p t : ℤ) ^ e t = 0)
    (hsub : ∀ J : Finset (Fin (m + 1)), J.Nonempty → J ≠ univ →
      ∑ t ∈ J, c t * (p t : ℤ) ^ e t ≠ 0) :
    ∃ (g : ℤ) (b : Fin (m + 1) → ℤ), (∀ t, c t * (p t : ℤ) ^ e t = g * b t) ∧
      ∀ t, (b t).natAbs ≤ (2 * G ^ (s + 1) * P ^ (s + 1)) ^ partial_sum_A A s := by
  obtain ⟨b, hb, hgcd⟩ :=
    Finset.extract_gcd (fun t => c t * (p t : ℤ) ^ e t) (Finset.univ_nonempty (α := Fin (m + 1)))
  set g := (univ : Finset (Fin (m + 1))).gcd fun t => c t * (p t : ℤ) ^ e t
  have hyb : ∀ t, c t * (p t : ℤ) ^ e t = g * b t := fun t => hb t (mem_univ t)
  have hg : g ≠ 0 := fun h0 => kernel_nonzero 0 (by rw [hyb, h0, zero_mul])
  have hpne : ∀ t, p t ≠ 0 := fun t => by
    rcases hp t with h | h
    · omega
    · exact h.ne_zero
  have h_tensor_nonzero : ∀ t, c t ≠ 0 := fun t h => kernel_nonzero t (by simp [h])
  have hG : 1 ≤ G := by
    have h1 : (1 : ℤ) ≤ |c 0| := Int.one_le_abs (h_tensor_nonzero 0)
    exact_mod_cast h1.trans (hc 0)
  have hP1 : 1 ≤ P := (Nat.one_le_iff_ne_zero.mpr (hpne 0)).trans (hP 0)
  have h_sum_monomial_eq : ∑ t, b t = 0 := by
    have h : g * ∑ t, b t = 0 := by
      rw [Finset.mul_sum, ← hsum]
      exact Finset.sum_congr rfl fun t _ => (hyb t).symm
    exact (mul_eq_zero.mp h).resolve_left hg
  have h_lin_ind_b : ∀ J : Finset (Fin (m + 1)), J.Nonempty → J ≠ univ → ∑ t ∈ J, b t ≠ 0 := by
    intro J left_kernel_of_one_minus_eps h_support_ne_univ h0
    apply hsub J left_kernel_of_one_minus_eps h_support_ne_univ
    rw [Finset.sum_congr rfl fun t _ => hyb t, ← Finset.mul_sum, h0, mul_zero]
  have key := hA m b h_sum_monomial_eq hgcd h_lin_ind_b
  refine ⟨g, b, hyb, fun t => ?_⟩
  have h1 : (b t).natAbs ≤ (2 * radical_height_and_lattice_definitions (∏ j, (b j).natAbs)) ^ A m := by
    have := key t
    rw [← Int.cast_abs, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have h2 : radical_height_and_lattice_definitions (∏ j, (b j).natAbs) ≤ G ^ (s + 1) * P ^ (s + 1) := by
    refine (product_divisibility_bound_height_and_lattice_definitions c b p e h_tensor_nonzero hpne fun j => Dvd.intro_left _ (hyb j).symm).trans ?_
    calc ∏ j, (c j).natAbs * p j ≤ ∏ _j : Fin (m + 1), G * P :=
          Finset.prod_le_prod fun j _ =>
            Nat.mul_le_mul (abs_le_natAbs_le (hc j)) (hP j)
      _ = (G * P) ^ (m + 1) := by simp
      _ ≤ (G * P) ^ (s + 1) := Nat.pow_le_pow_right (Nat.mul_pos hG hP1) (by omega)
      _ = G ^ (s + 1) * P ^ (s + 1) := mul_pow _ _ _
  have hbase : 1 ≤ 2 * G ^ (s + 1) * P ^ (s + 1) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hG _)) (pow_pos hP1 _)
  have h3 : A m ≤ partial_sum_A A s :=
    Finset.single_le_sum (f := A) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  calc (b t).natAbs ≤ (2 * radical_height_and_lattice_definitions (∏ j, (b j).natAbs)) ^ A m := h1
    _ ≤ (2 * (G ^ (s + 1) * P ^ (s + 1))) ^ A m := Nat.pow_le_pow_left (by omega) _
    _ = (2 * G ^ (s + 1) * P ^ (s + 1)) ^ A m := by rw [mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right hbase h3

theorem main_height_and_lattice_definitions (A : ℕ → ℕ) : exponent_bound_from_hypothesis A := by
  intro hA s G P ι _ _ hcard c p e I hc hp hP hI i hi j hj _ hpi
  obtain ⟨hI2, h_card_bound_12, h_sum_degree_bound, h_subscheme_empty⟩ := hI
  beta_reduce at h_card_bound_12 h_sum_degree_bound h_subscheme_empty
  have hIm : Fintype.card I = (I.card - 1) + 1 := by rw [Fintype.card_coe]; omega
  have hms : I.card - 1 ≤ s := by have := Finset.card_le_univ I; omega
  set σ : Fin (I.card - 1 + 1) ≃ I := (Fintype.equivFinOfCardEq hIm).symm
  set f : Fin (I.card - 1 + 1) → ι := fun t => (σ t : ι) with hf
  have hinj : Function.Injective f := Subtype.val_injective.comp σ.injective
  obtain ⟨g, b, hyb, continuous_on_ball⟩ := van_der_corput_type_factorization hA hms (fun t => c (f t))
    (fun t => p (f t)) (fun t => e (f t)) (fun t => hc _) (fun t => hp _) (fun t => hP _)
    (fun t => h_card_bound_12 _ (σ t).2)
    (by
      rw [← h_sum_degree_bound, ← Finset.sum_coe_sort I]
      exact Equiv.sum_comp σ (fun x : I => c x * (p x : ℤ) ^ e x))
    (by
      intro J left_kernel_of_one_minus_eps h_support_ne_univ
      rw [show ∑ t ∈ J, c (f t) * (p (f t) : ℤ) ^ e (f t) =
          ∑ x ∈ J.map ⟨f, hinj⟩, c x * (p x : ℤ) ^ e x by rw [Finset.sum_map]; rfl]
      refine h_subscheme_empty _ ?_ (left_kernel_of_one_minus_eps.map)
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun q_exists => h_support_ne_univ ?_⟩
      · obtain ⟨t, -, rfl⟩ := Finset.mem_map.mp hx
        exact (σ t).2
      · rw [Finset.eq_univ_iff_forall]
        intro t
        have hft : f t ∈ J.map ⟨f, hinj⟩ := by rw [q_exists]; exact (σ t).2
        obtain ⟨t', ht', h'⟩ := Finset.mem_map.mp hft
        exact hinj h' ▸ ht')
  have hfi : f (σ.symm ⟨i, hi⟩) = i := by simp [hf]
  have h_filter_cond : f (σ.symm ⟨j, hj⟩) = j := by simp [hf]
  have yi := hyb (σ.symm ⟨i, hi⟩)
  have yj := hyb (σ.symm ⟨j, hj⟩)
  simp only [hfi, h_filter_cond] at yi yj
  set bi := b (σ.symm ⟨i, hi⟩)
  set commutator_maps_B_to_L := b (σ.symm ⟨j, hj⟩)
  have hpri : (p i).Prime := (hp i).resolve_left hpi
  have h_find_spec : bi ≠ 0 := fun h => h_card_bound_12 i hi (by rw [yi, h, mul_zero])
  have nonzero_element : c j ≠ 0 := fun h => h_card_bound_12 j hj (by rw [h, zero_mul])
  have hcb : c j * bi ≠ 0 := mul_ne_zero nonzero_element h_find_spec
  have hbound : (c j * bi).natAbs ≤ exponential_bound_height_and_lattice_definitions A s G P := by
    rw [Int.natAbs_mul]
    calc (c j).natAbs * bi.natAbs ≤ G * (2 * G ^ (s + 1) * P ^ (s + 1)) ^ partial_sum_A A s :=
          Nat.mul_le_mul (abs_le_natAbs_le (hc j)) (continuous_on_ball _)
      _ = exponential_bound_height_and_lattice_definitions A s G P := by unfold exponential_bound_height_and_lattice_definitions; ring
  have hd : (p i : ℤ) ^ e i ∣ c j * bi * (p j : ℤ) ^ e j := by
    have h1 : (p i : ℤ) ^ e i ∣ c i * (p i : ℤ) ^ e i * commutator_maps_B_to_L :=
      Dvd.dvd.mul_right (Dvd.intro_left _ rfl) _
    have h2 : c i * (p i : ℤ) ^ e i * commutator_maps_B_to_L = c j * bi * (p j : ℤ) ^ e j := by
      linear_combination commutator_maps_B_to_L * yi - bi * yj
    rwa [h2] at h1
  refine ⟨fun kernel_nonzero => ?_, fun heq => ?_⟩
  · have hcop : IsCoprime ((p i : ℤ) ^ e i) ((p j : ℤ) ^ e j) := by
      have h : Nat.Coprime (p i) (p j) := by
        rcases hp j with h | h
        · rw [h]; exact Nat.coprime_one_right _
        · exact (Nat.coprime_primes hpri h).mpr kernel_nonzero
      exact (Nat.isCoprime_iff_coprime.mpr h).pow
    exact prime_power_divisor_bound_height_and_lattice_definitions hpri hcb (hcop.dvd_of_dvd_mul_right hd) hbound
  · rcases le_or_gt (e i) (e j) with h | h
    · have : 0 < (c j * bi).natAbs := Int.natAbs_pos.mpr hcb
      omega
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h.le
      rw [← heq, hk, pow_add, mul_comm ((p i : ℤ) ^ e j)] at hd
      have hk' := prime_power_divisor_bound_height_and_lattice_definitions hpri hcb
        ((mul_dvd_mul_iff_right (pow_ne_zero _ (by exact_mod_cast hpri.ne_zero))).mp hd) hbound
      omega

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
