module
public import Proofs.uniform_approximation_chain

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
open Finset
open scoped Pointwise Classical

private theorem finset_subset_smul_one {F : Type} [AddCommMonoid F] (A : Finset F) : A ⊆ h_folded_sumset 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem finset_subset_mul_one {F : Type} [CommMonoid F] (A : Finset F) : A ⊆ h_folded_productset 1 A := by
  intro a ha
  refine mem_image.mpr ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha, by simp⟩

private theorem add_iterated_sumset_subset_succ {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) :
    A + h_folded_sumset j A ⊆ h_folded_sumset (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.sum_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem mul_iterated_prodset_subset_succ {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) :
    A * h_folded_productset j A ⊆ h_folded_productset (j + 1) A := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  refine mem_image.mpr ⟨Fin.cons a x, Fintype.mem_piFinset.mpr fun i => ?_, Fin.prod_cons a x⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa using ha
  · simpa using Fintype.mem_piFinset.mp hx i

private theorem add_iterated_sumset_card_bound {F : Type} [AddCommMonoid F] (A : Finset F) (j : ℕ) : #(h_folded_sumset j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem mul_iterated_prodset_card_bound {F : Type} [CommMonoid F] (A : Finset F) (j : ℕ) : #(h_folded_productset j A) ≤ #A ^ j :=
  card_image_le.trans (by simp)

private theorem add_iterated_sumset_nonempty {F : Type} [AddCommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (h_folded_sumset j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem mul_iterated_prodset_nonempty {F : Type} [CommMonoid F] {A : Finset F} (hA : A.Nonempty) (j : ℕ) :
    (h_folded_productset j A).Nonempty :=
  (Fintype.piFinset_nonempty.mpr fun _ => hA).image _

private theorem add_iterated_sumset_subset_of_subset {F : Type} [AddCommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    h_folded_sumset h A ⊆ h_folded_sumset h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem mul_iterated_prodset_subset_of_subset {F : Type} [CommMonoid F] {A B : Finset F} (hAB : A ⊆ B) (h : ℕ) :
    h_folded_productset h A ⊆ h_folded_productset h B :=
  image_subset_image (Fintype.piFinset_subset _ _ fun _ => hAB)

private theorem mul_iterated_prodset_zero_free {F : Type} [Field F] {A : Finset F} (hA : (0 : F) ∉ A) (j : ℕ) :
    (0 : F) ∉ h_folded_productset j A := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := mem_image.mp h0
  refine prod_ne_zero_iff.mpr (fun i _ hi => hA ?_) hx0
  simpa [hi] using Fintype.mem_piFinset.mp hx i

private theorem growth_lemma_inductive_bound {n δ : ℝ} (hn : 0 < n) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (reduce_polynomial_identity_to_S : ∀ j, 1 ≤ j → j < h → n ^ (1 - δ) * f j < f (j + 1)) :
    ∀ j, 1 ≤ j → j ≤ h → n ^ ((j : ℝ) - δ * ((j : ℝ) - 1)) ≤ f j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro _; simpa using h1
  | succ j hj ih =>
    intro h_intro_96
    have exp_nilpotent_intertiner : ((j + 1 : ℕ) : ℝ) - δ * (((j + 1 : ℕ) : ℝ) - 1) = (1 - δ) + ((j : ℝ) - δ * ((j : ℝ) - 1)) := by
      push_cast; ring
    rw [exp_nilpotent_intertiner, Real.rpow_add hn]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.rpow_nonneg hn.le _)).trans
      (reduce_polynomial_identity_to_S j hj (by omega)).le

private theorem growth_lemma_step_exists {n ε : ℝ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (f : ℕ → ℝ) (h1 : n ≤ f 1) {h : ℕ}
    (hh : 1 ≤ h) (hlt : f h < n ^ ((h : ℝ) - ε)) :
    ∃ j, 1 ≤ j ∧ j < h ∧ f (j + 1) ≤ n ^ (1 - ε / h) * f j := by
  by_contra hcon
  push Not at hcon
  have hfh := growth_lemma_inductive_bound (δ := ε / h) (by linarith) f h1 hcon h hh le_rfl
  have h_nonneg_5 : (0 : ℝ) < h := by exact_mod_cast hh
  have exp_nilpotent_intertiner : (h : ℝ) - ε ≤ (h : ℝ) - ε / h * ((h : ℝ) - 1) := by
    have : ε / h * ((h : ℝ) - 1) = ε - ε / h := by field_simp
    rw [this]
    linarith [div_nonneg hε h_nonneg_5.le]
  exact absurd (hlt.trans_le ((Real.rpow_le_rpow_of_exponent_le hn exp_nilpotent_intertiner).trans hfh)) (lt_irrefl _)

private theorem sumset_prodset_card_lower_bound {h d N₀ : ℕ} {ε : ℝ} (hh : 2 ≤ h) (hε : 0 < ε)
    (hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → N₀ ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε / h / h)) < #(A * C))
    (F : Type) [Field F] [NumberField F] (hd : Module.finrank ℚ F ≤ d) (A : Finset F) (hA : A.Nonempty)
    (h0 : (0 : F) ∉ A) (hN : N₀ ≤ #A) :
    (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ) := by
  have hn1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < #A := by linarith
  by_contra hlt
  obtain ⟨hs, hp⟩ := max_lt_iff.mp (not_le.mp hlt)
  obtain ⟨j, hj1, h_intro_96, hjs⟩ := growth_lemma_step_exists hn1 hε.le (fun j => (#(h_folded_sumset j A) : ℝ))
    (by exact_mod_cast card_le_card (finset_subset_smul_one A)) (by omega) hs
  obtain ⟨k, from_membership, h_coeff_integrality, hkp⟩ := growth_lemma_step_exists hn1 hε.le (fun j => (#(h_folded_productset j A) : ℝ))
    (by exact_mod_cast card_le_card (finset_subset_mul_one A)) (by omega) hp
  have house_pow_le_pow_house : #A ≤ #A ^ h := Nat.le_self_pow (by omega) _
  have key := hN₀ F hd A (h_folded_sumset j A) (h_folded_productset k A) (#A ^ h) hA (add_iterated_sumset_nonempty hA j) (mul_iterated_prodset_nonempty hA k) h0
    (mul_iterated_prodset_zero_free h0 k) house_pow_le_pow_house ((add_iterated_sumset_card_bound A j).trans (Nat.pow_le_pow_right hA.card_pos h_intro_96.le))
    ((mul_iterated_prodset_card_bound A k).trans (Nat.pow_le_pow_right hA.card_pos h_coeff_integrality.le)) (hN.trans house_pow_le_pow_house)
  have hN : ((#A ^ h : ℕ) : ℝ) ^ (-(ε / h / h)) = (#A : ℝ) ^ (-(ε / h)) := by
    have height_bound_with_discriminant_height_and_lattice_definitions : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul quadratic_form_real_part_nonnegativity.le]
    congr 1
    field_simp
  have reduce_polynomial_identity_to_S : (#A : ℝ) ^ (1 - ε / h) = #A * (#A : ℝ) ^ (-(ε / h)) := by
    rw [sub_eq_add_neg, Real.rpow_add quadratic_form_real_part_nonnegativity, Real.rpow_one]
  rw [hN] at key
  rcases key with key | key
  · have hsub : (#(A + h_folded_sumset j A) : ℝ) ≤ #(h_folded_sumset (j + 1) A) := by
      exact_mod_cast card_le_card (add_iterated_sumset_subset_succ A j)
    have : (#(h_folded_sumset (j + 1) A) : ℝ) ≤ #A * #(h_folded_sumset j A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [reduce_polynomial_identity_to_S] at hjs
      linarith
    linarith
  · have hsub : (#(A * h_folded_productset k A) : ℝ) ≤ #(h_folded_productset (k + 1) A) := by
      exact_mod_cast card_le_card (mul_iterated_prodset_subset_succ A k)
    have : (#(h_folded_productset (k + 1) A) : ℝ) ≤ #A * #(h_folded_productset k A) * (#A : ℝ) ^ (-(ε / h)) := by
      rw [reduce_polynomial_identity_to_S] at hkp
      linarith
    linarith

theorem tower_growth_condition_holds : tower_growth_condition_entropy_density_shifted_bounds := by
  intro N₀ h_one_le_rpow hSP h d n hh F _ _ hd A hA
  set ε : ℝ := 1 / ((n : ℝ) + 1) with set_eps
  obtain ⟨ε', epsilon_def⟩ : ∃ ε', ε' = ε := ⟨_, rfl⟩
  have hε' : 0 < ε' := by rw [epsilon_def, set_eps]; positivity
  have h_eps_identity : ε' ≤ 1 := by
    rw [epsilon_def, set_eps, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h_eps_le : ε' ≤ ε := epsilon_def.le
  set n' := h ^ 2 * (n + 1) - 1 with hn'
  have succ_eq_mul_succ : n' + 1 = h ^ 2 * (n + 1) := Nat.sub_add_cancel (Nat.mul_pos (pow_pos (by omega) 2) (Nat.succ_pos n))
  have hη : ε' / h / h = 1 / ((n' : ℝ) + 1) := by
    have hc : ((n' : ℝ) + 1) = (h : ℝ) ^ 2 * ((n : ℝ) + 1) := by exact_mod_cast succ_eq_mul_succ
    have height_bound_with_discriminant_height_and_lattice_definitions : (h : ℝ) ≠ 0 := by exact_mod_cast (by omega : h ≠ 0)
    rw [hc, epsilon_def, set_eps]; field_simp
  set M : ℕ := N₀ d n' with matrix_def_proof
  have hN₀ : ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
        #A ≤ N → #B ≤ N → #C ≤ N → M ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A + B) ∨
          (#A * #C : ℝ) * (N : ℝ) ^ (-(ε' / h / h)) < #(A * C) := by
    rw [hη]; exact hSP d n'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast h_one_le_rpow d n'
  have omega1_relation : (M : ℝ) ≠ 0 := by linarith
  have key : 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε) ≤ max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ) := by
    have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    have h_val_times_pow : (2 : ℝ) ≤ h := by exact_mod_cast hh
    have hcard : #A ≤ #(A.erase 0) + 1 := by
      have := pred_card_le_card_erase (s := A) (a := (0 : F))
      omega
    have hmax : (1 : ℝ) ≤ max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ) :=
      le_max_of_le_left (by exact_mod_cast (add_iterated_sumset_nonempty hA h).card_pos)
    rcases lt_or_ge #(A.erase 0) M with h_j_bound_2 | h_vanishing_graded
    · have h_extra_28 : (#A : ℝ) ≤ M := by exact_mod_cast (by omega : #A ≤ M)
      have hrp : (#A : ℝ) ^ ((h : ℝ)     - ε) ≤ (M : ℝ) ^ h := by
        refine (Real.rpow_le_rpow_of_exponent_le hA1 (by linarith : (h : ℝ) - ε ≤ h)).trans ?_
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) h_extra_28 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h)     * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h)    * (M : ℝ) ^ h := by gcongr
        _ = 1 / 2 ^ h := by field_simp
        _ ≤ 1 := by rw [div_le_one (by   positivity)]; exact one_le_pow₀ (by norm_num)
        _ ≤ _ := hmax
    · have one_le_a_prime : 1 ≤ #(A.erase 0) := (h_one_le_rpow d n').trans h_vanishing_graded
      have hA' : (A.erase 0).Nonempty := card_pos.mp one_le_a_prime
      have key := sumset_prodset_card_lower_bound hh hε' hN₀ F hd (A.erase 0) hA' (notMem_erase 0 A)
        h_vanishing_graded
      have hmono : max (#(h_folded_sumset h (A.erase 0)) : ℝ) (#(h_folded_productset h (A.erase 0)) : ℝ) ≤
          max (#(h_folded_sumset h A) : ℝ) (#(h_folded_productset h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (add_iterated_sumset_subset_of_subset (erase_subset 0 A) h))
          (by exact_mod_cast card_le_card (mul_iterated_prodset_subset_of_subset (erase_subset 0 A) h))
      have h2 : (#A : ℝ) ≤ 2 * #(A.erase 0) := by exact_mod_cast (by omega : #A ≤ 2 * #(A.erase 0))
      have exp_nilpotent_intertiner : 0 ≤ (h : ℝ) - ε' := by linarith
      have hA2 : (#A : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') := by
        refine (Real.rpow_le_rpow (by positivity) h2 exp_nilpotent_intertiner).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        gcongr
        calc (2 : ℝ) ^ ((h : ℝ) - ε') ≤ 2 ^ (h : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 ^ h := Real.rpow_natCast 2 h
      calc 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε)
          ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (#A : ℝ) ^ ((h : ℝ) - ε') := by
            gcongr
        _ ≤ 1 / (2 ^ h * (M : ℝ) ^ h) * (2 ^ h * (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε')) := by gcongr
        _ = (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') / (M : ℝ) ^ h := by field_simp
        _ ≤ (#(A.erase 0) : ℝ) ^ ((h : ℝ) - ε') :=
            div_le_self (by positivity) (one_le_pow₀ hM1)
        _ ≤ _ := key.trans hmono
  have hc : (0 : ℝ) < 2 ^ h * (M : ℝ) ^ h := mul_pos (pow_pos two_pos h) (pow_pos (by linarith) h)
  rw [one_div_mul_eq_div, div_le_iff₀ hc] at key
  push_cast
  rw [mul_pow]
  linarith

end valuation_height_bounds_3.entropy_axioms_and_sumset_bounds.growth_bound_monotonicity
