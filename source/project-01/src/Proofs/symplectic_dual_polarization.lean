module
public import Proofs.dual_theta_injectivity

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
namespace dual_rational_subgroup
open dual_theta_injectivity

variable {g : ℕ}

def lift_fraction_ring (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : Fin g ⊕ Fin g → ℚ := fun j => (n j : ℚ) / M

def mk_word (M : ℕ) (n : Fin g ⊕ Fin g → ℤ) : bounded_by_iterate_transcendence_lift_instances g M := fun j => (n j : ZMod (M ^ 2))

theorem dual_map_additive (l q q' : Fin g ⊕ Fin g → ℚ) : swap_properties l (q + q') = swap_properties l q + swap_properties l q' := by
  unfold swap_properties
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring

theorem dual_map_negation (l q : Fin g ⊕ Fin g → ℚ) : swap_properties l (-q) = -swap_properties l q := by
  unfold swap_properties
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring

def subgroup_from_integer_lift (M : ℕ) (P : AddSubgroup (Fin g ⊕ Fin g → ℚ)) : AddSubgroup (bounded_by_iterate_transcendence_lift_instances g M) where
  carrier := {a | ∃ n, mk_word M n = a ∧ lift_fraction_ring M n ∈ P}
  zero_mem' := ⟨0, by funext j; simp [mk_word], by convert P.zero_mem using 1; funext j; simp [lift_fraction_ring]⟩
  add_mem' := by
    rintro _ _ ⟨n, rfl, hn⟩ ⟨n', rfl, hn'⟩
    exact ⟨n + n', by funext j; simp [mk_word], by convert P.add_mem hn hn' using 1; funext j; simp [lift_fraction_ring, add_div]⟩
  neg_mem' := by
    rintro _ ⟨n, rfl, hn⟩
    exact ⟨-n, by funext j; simp [mk_word], by convert P.neg_mem hn using 1; funext j; simp [lift_fraction_ring, neg_div]⟩

theorem zmod_eq_implies_rational_diff_multiple_of_M {M : ℕ} (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : mk_word M n = mk_word M n') :
    ∃ k : Fin g ⊕ Fin g → ℤ, lift_fraction_ring M n = lift_fraction_ring M n' + fun j => (M : ℚ) * k j := by
  have hk : ∀ j, ∃ k : ℤ, n j = n' j + (M : ℤ) ^ 2 * k := fun j => by
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (n' j) (n j) (M ^ 2)).1 (congrFun h j).symm
    exact ⟨k, by push_cast at hk; linarith⟩
  choose k hk using hk
  have omega1_relation : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨k, funext fun j => ?_⟩
  simp only [lift_fraction_ring, Pi.add_apply]
  rw [hk j]
  push_cast
  field_simp

theorem subgroup_membership_iff {M : ℕ} (hM : 0 < M) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) {n : Fin g ⊕ Fin g → ℤ} :
    mk_word M n ∈ subgroup_from_integer_lift M P ↔ lift_fraction_ring M n ∈ P := by
  refine ⟨?_, fun h => ⟨n, rfl, h⟩⟩
  rintro ⟨n', h, hn'⟩
  obtain ⟨k, hk⟩ := zmod_eq_implies_rational_diff_multiple_of_M hM h.symm
  rw [hk]
  exact P.add_mem hn' (hP k)

theorem polarization_condition_dual_rational_subgroup {M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {P : AddSubgroup (Fin g ⊕ Fin g → ℚ)}
    (hP : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ P) (hden : ∀ q ∈ P, ∃ n, q = lift_fraction_ring M n)
    (Q : (Fin g → ℂ) → Prop) (hQ : ∀ z, Q z ↔ ∃ q ∈ P, z = affine_transform τ q) : residue_pair_def τ M Q (subgroup_from_integer_lift M P) := by
  intro z
  rw [hQ]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, rfl⟩ := hden q hq
    exact ⟨n, rfl, (subgroup_membership_iff hM hP).2 hq⟩
  · rintro ⟨n, rfl, hn⟩
    exact ⟨lift_fraction_ring M n, (subgroup_membership_iff hM hP).1 hn, rfl⟩

def tau_add_monoid_hom (τ : Matrix (Fin g) (Fin g) ℂ) : (Fin g ⊕ Fin g → ℚ) →+ (Fin g → ℂ) := AddMonoidHom.mk' (affine_transform τ) (additive_galois_character_theta_congruence_2 τ)

public theorem dual_implication_main_result_dual_rational_subgroup : dual_implication_to_lattice_decomposition := by
  intro h_intro_var_17 _ g M hM τ hEven hτ E _ _ x hx Θ Λ hT one_le_lambda h_even_condition
  obtain ⟨-, -, -, -, hinj, -⟩ := h_intro_var_17 g M hM τ hEven hτ
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  have omega1_relation : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let comap_add_subgroup : AddSubgroup (Fin g ⊕ Fin g → ℚ) := Λ.comap (tau_add_monoid_hom τ)
  have hint : ∀ q ∈ comap_add_subgroup, ∃ k : Fin g ⊕ Fin g → ℤ, q = fun j => (k j : ℚ) := by
    intro q hq
    obtain ⟨k, hk⟩ := one_le_lambda _ hq
    refine ⟨k, hinj ?_⟩
    change affine_transform τ q = _ at hk
    rw [hk]
    congr 1
    funext j
    simp
  have h_scaled_mem : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ comap_add_subgroup := fun k => h_even_condition _ ⟨k, rfl⟩
  let PD : AddSubgroup (Fin g ⊕ Fin g → ℚ) :=
    { carrier := {q | ∀ l ∈ comap_add_subgroup, ∃ k : ℤ, swap_properties l q = k}
      zero_mem' := fun l _ => ⟨0, by simp [swap_properties]⟩
      add_mem' := fun {q q'} hq hq' l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        obtain ⟨k', hk'⟩ := hq' l hl
        exact ⟨k + k', by rw [dual_map_additive, hk, hk']; push_cast; ring⟩
      neg_mem' := fun {q} hq l hl => by
        obtain ⟨k, hk⟩ := hq l hl
        exact ⟨-k, by rw [dual_map_negation, hk]; push_cast; ring⟩ }
  have scaled_k_in_pd : ∀ k : Fin g ⊕ Fin g → ℤ, (fun j => (M : ℚ) * k j) ∈ PD := by
    intro k l hl
    obtain ⟨l', rfl⟩ := hint l hl
    exact ⟨∑ i, (l' (.inl i) * (M * k (.inr i)) - l' (.inr i) * (M * k (.inl i))), by simp [swap_properties]⟩
  have h_covered_by_normalize : ∀ q ∈ comap_add_subgroup, ∃ n, q = lift_fraction_ring M n := by
    intro q hq
    obtain ⟨k, rfl⟩ := hint q hq
    exact ⟨fun j => M * k j, funext fun j => by simp [lift_fraction_ring]; field_simp⟩
  have h_pd_normalize : ∀ q ∈ PD, ∃ n, q = lift_fraction_ring M n := by
    intro q hq
    have hc : ∀ j, ∃ c : ℤ, (M : ℚ) * q j = c := by
      intro j
      cases j with
      | inl i =>
        obtain ⟨k, hk⟩ := hq _ (h_scaled_mem (Pi.single (Sum.inr i) 1))
        have e : swap_properties (fun j => (M : ℚ) * ((Pi.single (Sum.inr i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            -((M : ℚ) * q (Sum.inl i)) := by
          simp [swap_properties, Pi.single_apply]
        exact ⟨-k, by push_cast; linarith⟩
      | inr i =>
        obtain ⟨k, hk⟩ := hq _ (h_scaled_mem (Pi.single (Sum.inl i) 1))
        have e : swap_properties (fun j => (M : ℚ) * ((Pi.single (Sum.inl i) (1 : ℤ) : Fin g ⊕ Fin g → ℤ) j : ℚ)) q =
            (M : ℚ) * q (Sum.inr i) := by
          simp [swap_properties, Pi.single_apply]
        exact ⟨k, by linarith⟩
    choose c hc using hc
    exact ⟨c, funext fun j => by simp only [lift_fraction_ring]; rw [← hc j]; field_simp⟩
  refine ⟨subgroup_from_integer_lift M comap_add_subgroup, subgroup_from_integer_lift M PD, ⟨?_, ?_⟩, polarization_condition_dual_rational_subgroup hM τ h_scaled_mem h_covered_by_normalize _ ?_,
    polarization_condition_dual_rational_subgroup hM τ scaled_k_in_pd h_pd_normalize _ ?_⟩
  · rintro a ⟨n, rfl, hn⟩
    obtain ⟨n', h1, h2⟩ := (hT.periods (affine_transform τ (lift_fraction_ring M n))).1 (one_le_lambda _ hn)
    have hnn : n = n' := by
      funext j
      have h3 := congrFun (hinj h1) j
      simp only [lift_fraction_ring] at h3
      rw [div_left_inj' omega1_relation] at h3
      exact_mod_cast h3
    subst hnn
    exact h2
  · intro m
    obtain ⟨n, rfl⟩ : ∃ n, mk_word M n = m := ⟨integer_lift_of_valued_vector m, dual_zmod_cast_eq_self m⟩
    rw [subgroup_membership_iff hM scaled_k_in_pd]
    constructor
    · rintro hD a ⟨nonarchimedean_valuation_sum_bound, rfl, hna⟩
      obtain ⟨l, hl⟩ := hint _ hna
      have h_le_add_eq : nonarchimedean_valuation_sum_bound = fun j => (M : ℤ) * l j := by
        funext j
        have h3 := congrFun hl j
        simp only [lift_fraction_ring] at h3
        rw [div_eq_iff omega1_relation] at h3
        have h4 : (nonarchimedean_valuation_sum_bound j : ℚ) = M * l j := by rw [h3]; ring
        exact_mod_cast h4
      subst h_le_add_eq
      obtain ⟨k, hk⟩ := hD _ (hl ▸ hna)
      exact (hT.pair l n).2 ⟨k, hk⟩
    · intro hfix q hq
      obtain ⟨l, rfl⟩ := hint q hq
      have haG : mk_word M (fun j => (M : ℤ) * l j) ∈ subgroup_from_integer_lift M comap_add_subgroup :=
        ⟨_, rfl, by convert hq using 1; funext j; simp [lift_fraction_ring]; field_simp⟩
      exact (hT.pair l n).1 (hfix _ haG)
  · intro z
    show z ∈ Λ ↔ _
    refine ⟨fun hz => ?_, fun ⟨q, hq, h_witness_116⟩ => h_witness_116 ▸ hq⟩
    obtain ⟨k, hk⟩ := one_le_lambda z hz
    exact ⟨_, show affine_transform τ _ ∈ Λ from hk ▸ hz, hk⟩
  · intro z
    exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h2, h1⟩, fun ⟨q, h2, h1⟩ => ⟨q, h1, h2⟩⟩

end dual_rational_subgroup
end bounded_height_framework_2.gaussian_theta_transformations.Dual
