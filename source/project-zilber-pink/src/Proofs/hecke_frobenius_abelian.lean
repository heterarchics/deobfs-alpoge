import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function
import Proofs.coprime_ideal_quotient
import Proofs.hecke_character_frobenius
import Proofs.cyclic_group_character

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem injective_char_implies_abelian_artin_l_frobenius_2 (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    (a b : Gal(L/K)) : a * b = b * a :=
  hψ (by rw [map_mul, map_mul, mul_comm])

private theorem maximal_ideal_ne_bot_artin_l_frobenius (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ := by
  rintro rfl
  exact RingOfIntegers.not_isField K (Ring.isField_iff_maximal_bot.mpr hp)

private theorem char_frobenius_existence (ψ : Gal(L/K) →* ℂˣ) (I : Ideal (𝓞 K)) :
    ∃ g : Gal(L/K), L_function_partial_product K L ψ I = ψ g := by
  unfold L_function_partial_product
  generalize UniqueFactorizationMonoid.normalizedFactors I = s
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | cons a s ih =>
    obtain ⟨g, hg⟩ := ih
    exact ⟨main_conclusion_under_induction K L a * g, by rw [Multiset.map_cons, Multiset.prod_cons, hg, map_mul, Units.val_mul]⟩

private theorem exists_coprime_ideal_trivial_frobenius (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ L_function_partial_product K L ψ I = ψ 1 :=
  ⟨⊤, top_ne_bot, (sign_maps_zeta_bounds.top_ideal_coprime m).2, by rw [artin_l_trivial_ideal, map_one, Units.val_one]⟩

private theorem exists_coprime_ideal_prescribed_frobenius (ψ : Gal(L/K) →* ℂˣ) (m : Ideal (𝓞 K))
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ has_ramification_above K L p ∧ IsCoprime p m ∧ main_conclusion_under_induction K L p = g} = ⊤) (g : Gal(L/K)) :
    ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ IsCoprime I m ∧ L_function_partial_product K L ψ I = ψ g := by
  have hg : g ∈ Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ has_ramification_above K L p ∧ IsCoprime p m ∧ main_conclusion_under_induction K L p = g} := hsurj ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨p, hp, -, pm_intertwining, rfl⟩ := hx
    exact ⟨p, maximal_ideal_ne_bot_artin_l_frobenius p hp, pm_intertwining,
      frobenius_artin_reciprolog_compatibility ψ hp (maximal_ideal_ne_bot_artin_l_frobenius p hp)⟩
  | one => exact exists_coprime_ideal_trivial_frobenius ψ m
  | mul x y _ _ hx hy =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    obtain ⟨J, j_squared_eq_neg_one, h_in_restrict_support, left_kernel_of_one_minus_eps⟩ := hy
    obtain ⟨h0, hc⟩ := sign_maps_zeta_bounds.ideal_coprime_mul ⟨hI0, hIm⟩ ⟨j_squared_eq_neg_one, h_in_restrict_support⟩
    exact ⟨I * J, h0, hc, by rw [artin_l_multiplicative ψ hI0 j_squared_eq_neg_one, hI, left_kernel_of_one_minus_eps, map_mul, Units.val_mul]⟩
  | inv x _ hx =>
    obtain ⟨I, hI0, hIm, hI⟩ := hx
    have house_pow_le_pow_house : ∀ n : ℕ, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ IsCoprime J m ∧
        L_function_partial_product K L ψ J = ψ (x ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]; exact exists_coprime_ideal_trivial_frobenius ψ m
      | succ n ihn =>
        obtain ⟨J, j_squared_eq_neg_one, h_in_restrict_support, left_kernel_of_one_minus_eps⟩ := ihn
        obtain ⟨h0, hc⟩ := sign_maps_zeta_bounds.ideal_coprime_mul ⟨j_squared_eq_neg_one, h_in_restrict_support⟩ ⟨hI0, hIm⟩
        exact ⟨J * I, h0, hc, by
          rw [artin_l_multiplicative ψ j_squared_eq_neg_one hI0, left_kernel_of_one_minus_eps, hI, pow_succ, map_mul, Units.val_mul]⟩
    have hinv : x⁻¹ = x ^ (orderOf x - 1) :=
      inv_eq_of_mul_eq_one_left (by rw [pow_sub_one_mul (orderOf_pos x).ne', pow_orderOf_eq_one])
    rw [hinv]
    exact house_pow_le_pow_house _

private theorem injective_hecke_card_range_eq_degree (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    Nat.card (Set.range fun g : Gal(L/K) => (ψ g : ℂ)) = Module.finrank K L := by
  rw [← Nat.card_congr (Equiv.ofInjective (fun g : Gal(L/K) => (ψ g : ℂ))
      (Units.val_injective.comp hψ))]
  convert IsGalois.card_aut_eq_finrank K L using 1

private theorem finiteness_of_max_index_condition (m : Ideal (𝓞 K)) (hidx : equiv_class_count K L m = Module.finrank K L) :
    Finite (sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m) := by
  apply Nat.finite_of_card_ne_zero
  rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient, hidx]
  exact Module.finrank_pos.ne'


theorem hecke_trivial_iff_split_forward (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_max_ideal_bound : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K L p → m ≤ p)
    (hidx : equiv_class_count K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ has_ramification_above K L p ∧ IsCoprime p m ∧ main_conclusion_under_induction K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → equiv_ideal_relation K L m I ⊤ →
      L_function_partial_product K L ψ I = 1) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (L_function_partial_product K L ψ I = 1 ↔ equiv_ideal_relation K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finiteness_of_max_index_condition m hidx
  have hab : ∀ a b : Gal(L/K), a * b = b * a := injective_char_implies_abelian_artin_l_frobenius_2 ψ hψ
  have h_deformation : ∀ a : 𝓞 K, totally_positive_mod_m K L m a → L_function_partial_product K L ψ (Ideal.span {a}) = 1 := by
    intro a ha
    have h0 : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    refine h _ h0 (sign_maps_zeta_bounds.span_coprime_of_congruent_one ha.1 ha.2.1).2
      ⟨1, a, ⊤, ⊤, sign_maps_zeta_bounds.adapted_one m, ha, top_ne_bot, top_ne_bot, ?_, ?_, ?_⟩
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · rw [← Ideal.one_eq_top]; exact isCoprime_one_left
    · simp [Ideal.relNorm_top]
  have hconst : ∀ J J' : Ideal (𝓞 K), J ≠ ⊥ → J' ≠ ⊥ → equiv_ideal_relation K L m J J' →
      L_function_partial_product K L ψ J = L_function_partial_product K L ψ J' := by
    rintro J J' left_kernel_of_one_minus_eps hJ' ⟨a, b, A, B, ha, hb, hA, hB, h_key_result_3, b_le_approximation, heq⟩
    have hsa : Ideal.span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha.1
    have quadratic_form_bound_by_rank : Ideal.span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hb.1
    have hnA : Ideal.relNorm (𝓞 K) A ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hnB : Ideal.relNorm (𝓞 K) B ≠ ⊥ := by rwa [Ne, Ideal.relNorm_eq_bot_iff]
    have hpa : Ideal.span {a} * Ideal.relNorm (𝓞 K) A ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hsa, hnA⟩
    have hpb : Ideal.span {b} * Ideal.relNorm (𝓞 K) B ≠ ⊥ := by
      rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨quadratic_form_bound_by_rank, hnB⟩
    have e := congrArg (L_function_partial_product K L ψ) heq
    rw [artin_l_multiplicative ψ hpa left_kernel_of_one_minus_eps, artin_l_multiplicative ψ hsa hnA, artin_l_multiplicative ψ hpb hJ',
      artin_l_multiplicative ψ quadratic_form_bound_by_rank hnB, h_deformation a ha, h_deformation b hb, hecke_char_trivial_on_coprime_norm hab ψ h_max_ideal_bound hA h_key_result_3,
      hecke_char_trivial_on_coprime_norm hab ψ h_max_ideal_bound hB b_le_approximation] at e
    simpa using e
  let χ : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m → ℂ := fun x => L_function_partial_product K L ψ (Classical.choose (sign_maps_zeta_bounds.quotient_surjective_sign_maps_zeta_bounds x))
  have hχ : ∀ (J : Ideal (𝓞 K)) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m),
      χ (sign_maps_zeta_bounds.mk_coprime_ideal_class left_kernel_of_one_minus_eps) = L_function_partial_product K L ψ J := by
    intro J left_kernel_of_one_minus_eps
    obtain ⟨hJ', heq⟩ := Classical.choose_spec (sign_maps_zeta_bounds.quotient_surjective_sign_maps_zeta_bounds (sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) left_kernel_of_one_minus_eps))
    exact hconst _ _ hJ'.1 left_kernel_of_one_minus_eps.1 ((sign_maps_zeta_bounds.mk_eq_iff_congruent hJ' left_kernel_of_one_minus_eps).mp heq)
  have hmem : ∀ x, χ x ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro x
    obtain ⟨g, hg⟩ := char_frobenius_existence ψ (Classical.choose (sign_maps_zeta_bounds.quotient_surjective_sign_maps_zeta_bounds x))
    exact ⟨g, hg.symm⟩
  let f : sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m → Set.range fun g : Gal(L/K) => (ψ g : ℂ) := fun x => ⟨χ x, hmem x⟩
  have hf : Function.Surjective f := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, j_squared_eq_neg_one, h_in_restrict_support, left_kernel_of_one_minus_eps⟩ := exists_coprime_ideal_prescribed_frobenius ψ m hsurj g
    exact ⟨sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) ⟨j_squared_eq_neg_one, h_in_restrict_support⟩, Subtype.ext (by simp only [f, hχ, left_kernel_of_one_minus_eps])⟩
  have hbij : Function.Bijective f := hf.bijective_of_nat_card_le (by
    rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient, hidx, injective_hecke_card_range_eq_degree ψ hψ])
  constructor
  · intro h1
    have e : f (sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) ⟨hI0, hIm⟩) = f (sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) (sign_maps_zeta_bounds.top_ideal_coprime m)) :=
      Subtype.ext (by simp only [f, hχ, h1, artin_l_trivial_ideal])
    exact (sign_maps_zeta_bounds.mk_eq_iff_congruent _ _).mp (hbij.1 e)
  · exact h I hI0 hIm

theorem hecke_trivial_iff_split_backward (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ)
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (h_max_ideal_bound : ∀ p : Ideal (𝓞 K), p.IsMaximal → has_ramification_above K L p → m ≤ p)
    (hidx : equiv_class_count K L m = Module.finrank K L)
    (hsurj : Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧
      ¬ has_ramification_above K L p ∧ IsCoprime p m ∧ main_conclusion_under_induction K L p = g} = ⊤)
    (h : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m → L_function_partial_product K L ψ I = 1 →
      equiv_ideal_relation K L m I ⊤) :
    ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I m →
      (L_function_partial_product K L ψ I = 1 ↔ equiv_ideal_relation K L m I ⊤) := by
  classical
  intro I hI0 hIm
  have := finiteness_of_max_index_condition m hidx
  have := sign_maps_zeta_bounds.coprime_ideal_quotient_cancel_mul K L m
  have h_wd_eq : ∀ (J J' : Ideal (𝓞 K)) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) (hJ' : J' ≠ ⊥ ∧ IsCoprime J' m),
      L_function_partial_product K L ψ J = L_function_partial_product K L ψ J' → sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) left_kernel_of_one_minus_eps = sign_maps_zeta_bounds.mk_coprime_ideal_class hJ' := by
    intro J J' left_kernel_of_one_minus_eps hJ' heq
    obtain ⟨g, hg⟩ := char_frobenius_existence ψ J'
    obtain ⟨N, valuation_bound_submodule_2, mem_adjoin_inverse_eval, hN⟩ := exists_coprime_ideal_prescribed_frobenius ψ m hsurj g⁻¹
    have h_n_inl : N ≠ ⊥ ∧ IsCoprime N m := ⟨valuation_bound_submodule_2, mem_adjoin_inverse_eval⟩
    have house_one_le_one_house_function_and_theta_polynomials : (ψ g : ℂ) * ψ g⁻¹ = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have h1 : L_function_partial_product K L ψ (J * N) = 1 := by
      rw [artin_l_multiplicative ψ left_kernel_of_one_minus_eps.1 valuation_bound_submodule_2, heq, hg, hN, house_one_le_one_house_function_and_theta_polynomials]
    have h2 : L_function_partial_product K L ψ (J' * N) = 1 := by
      rw [artin_l_multiplicative ψ hJ'.1 valuation_bound_submodule_2, hg, hN, house_one_le_one_house_function_and_theta_polynomials]
    have r1 := (sign_maps_zeta_bounds.mk_eq_iff_congruent (M := L) (sign_maps_zeta_bounds.ideal_coprime_mul left_kernel_of_one_minus_eps h_n_inl) (sign_maps_zeta_bounds.top_ideal_coprime m)).mpr
      (h _ (sign_maps_zeta_bounds.ideal_coprime_mul left_kernel_of_one_minus_eps h_n_inl).1 (sign_maps_zeta_bounds.ideal_coprime_mul left_kernel_of_one_minus_eps h_n_inl).2 h1)
    have r2 := (sign_maps_zeta_bounds.mk_eq_iff_congruent (M := L) (sign_maps_zeta_bounds.ideal_coprime_mul hJ' h_n_inl) (sign_maps_zeta_bounds.top_ideal_coprime m)).mpr
      (h _ (sign_maps_zeta_bounds.ideal_coprime_mul hJ' h_n_inl).1 (sign_maps_zeta_bounds.ideal_coprime_mul hJ' h_n_inl).2 h2)
    have e1 : sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) left_kernel_of_one_minus_eps * sign_maps_zeta_bounds.mk_coprime_ideal_class h_n_inl = 1 := by
      rw [← sign_maps_zeta_bounds.mk_mul_homomorphism, ← sign_maps_zeta_bounds.mk_top_ideal_eq_one]; exact r1
    have e2 : sign_maps_zeta_bounds.mk_coprime_ideal_class (M := L) hJ' * sign_maps_zeta_bounds.mk_coprime_ideal_class h_n_inl = 1 := by
      rw [← sign_maps_zeta_bounds.mk_mul_homomorphism, ← sign_maps_zeta_bounds.mk_top_ideal_eq_one]; exact r2
    exact mul_right_cancel (e1.trans e2.symm)
  have hV : ∀ v : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)),
      ∃ J : Ideal (𝓞 K), (J ≠ ⊥ ∧ IsCoprime J m) ∧ L_function_partial_product K L ψ J = v := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨J, j_squared_eq_neg_one, h_in_restrict_support, left_kernel_of_one_minus_eps⟩ := exists_coprime_ideal_prescribed_frobenius ψ m hsurj g
    exact ⟨J, ⟨j_squared_eq_neg_one, h_in_restrict_support⟩, left_kernel_of_one_minus_eps⟩
  let G : Set.range (fun g : Gal(L/K) => (ψ g : ℂ)) → sign_maps_zeta_bounds.coprime_ideal_quotient_type K L m :=
    fun v => sign_maps_zeta_bounds.mk_coprime_ideal_class (Classical.choose_spec (hV v)).1
  have hmem : ∀ J : Ideal (𝓞 K), L_function_partial_product K L ψ J ∈ Set.range fun g : Gal(L/K) => (ψ g : ℂ) := by
    intro J
    obtain ⟨g, hg⟩ := char_frobenius_existence ψ J
    exact ⟨g, hg.symm⟩
  have hG : ∀ (J : Ideal (𝓞 K)) (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m),
      G ⟨L_function_partial_product K L ψ J, hmem J⟩ = sign_maps_zeta_bounds.mk_coprime_ideal_class left_kernel_of_one_minus_eps := fun J left_kernel_of_one_minus_eps =>
    h_wd_eq _ _ _ left_kernel_of_one_minus_eps (Classical.choose_spec (hV ⟨L_function_partial_product K L ψ J, hmem J⟩)).2
  have h_q_2 : Function.Surjective G := by
    intro x
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := sign_maps_zeta_bounds.quotient_surjective_sign_maps_zeta_bounds x
    exact ⟨_, hG J left_kernel_of_one_minus_eps⟩
  have hbij : Function.Bijective G := h_q_2.bijective_of_nat_card_le (by
    rw [sign_maps_zeta_bounds.card_coprime_ideal_quotient, hidx, injective_hecke_card_range_eq_degree ψ hψ])
  constructor
  · exact h I hI0 hIm
  · intro hrel
    have e : G ⟨L_function_partial_product K L ψ I, hmem I⟩ = G ⟨L_function_partial_product K L ψ ⊤, hmem ⊤⟩ := by
      rw [hG I ⟨hI0, hIm⟩, hG ⊤ (sign_maps_zeta_bounds.top_ideal_coprime m)]
      exact (sign_maps_zeta_bounds.mk_eq_iff_congruent _ _).mpr hrel
    have := congrArg Subtype.val (hbij.1 e)
    simpa [artin_l_trivial_ideal] using this

end

end artin_l_frobenius

end invariant_function_structure
