module
public import Proofs.krull_dim_height_formula

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

private lemma withbot_nat_succ_le_neg {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem height_one_integral_bound_implies_codimension_bound : conjecture_height_one_integral_height_bound_implies := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, inner_product_nonneg⟩ := hA k R
  have h_sum_in_span : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have h_q_exists_3 : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro h_log_height_nonneg_2
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← h_log_height_nonneg_2]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have h_q_plus_one_bound : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => h_q_exists_3 (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have rational_submodule_ext := inner_product_nonneg Q hQ h_q_plus_one_bound
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have h_bilinear_bound_2 : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have h_krull_dim_le : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact withbot_nat_succ_le_neg rational_submodule_ext (h_sum_in_span ▸ hdim) (h_bilinear_bound_2 ▸ h_krull_dim_le)

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
