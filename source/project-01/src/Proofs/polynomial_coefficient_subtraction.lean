module
public import Proofs.graded_complex_coefficient_chain

public section

universe u

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

variable {ι B : Type u} [CommRing B] {κ : Type*}

private theorem coeff_support_of_sub {f g : add_monoid_algebra_int_indexed ι B} {a : ι → ℤ}
    (ha : a ∈ (f - g).coeff.support) : a ∈ f.coeff.support ∨ a ∈ g.coeff.support := by
  classical
  exact Finset.mem_union.1 (Finsupp.support_sub ha)

private theorem uniform_card_and_degree.sub_2 {n : ℕ} {c d : Finset ι → κ → add_monoid_algebra_int_indexed ι B}
    (hc : uniform_card_and_degree n c) (hd : uniform_card_and_degree n d) : uniform_card_and_degree n (c - d) where
  card_eq J left_kernel_of_one_minus_eps := by
    by_contra hn
    have hc0 : c J = 0 := by_contra fun h => hn (hc.card_eq J h)
    have moller_character_formula : d J = 0 := by_contra fun h => hn (hd.card_eq J h)
    exact left_kernel_of_one_minus_eps (by simp [hc0, moller_character_formula])
  atom_in_empty_support J l a ha :=
    (coeff_support_of_sub ha).elim (hc.atom_in_empty_support J l a) (hd.atom_in_empty_support J l a)

private theorem degree_shifted_by_twist.sub_2 [Fintype ι] {μ : κ → ℤ}
    {c d : Finset ι → κ → add_monoid_algebra_int_indexed ι B} (hc : degree_shifted_by_twist μ c)
    (hd : degree_shifted_by_twist μ d) : degree_shifted_by_twist μ (c - d) := fun J l a ha =>
  (coeff_support_of_sub ha).elim (hc J l a) (hd J l a)

private theorem nat_degree_sub [LinearOrder ι] {M : Type*} [AddCommGroup M] (c d : Finset ι → M) :
    alternating_sum_over_subsets (c - d) = alternating_sum_over_subsets c - alternating_sum_over_subsets d := by
  funext J
  simp [alternating_sum_over_subsets, smul_sub, Finset.sum_sub_distrib]

theorem full_coefficient_implication_chain_holds : full_coefficient_implication_chain.{u} := by
  intro iterated_deriv_eq hdiff hact hcomm hlift hloc h_flatness ι B _ _ _ _ C q n m d₀ hn hex reduce_polynomial_identity_to_S c e hc hch he
    hce
  obtain ⟨e₁, he₁, h_lift_prop, lift_result_2⟩ := hlift ι B C q (n + 1) m e he
    (hce ▸ (hdiff ι B _ n (C.twist_shift q m) c).2 hch)
  have h_diff_result := hdiff ι B _ (n + 1) (C.twist_shift (q + 1) m) e₁
  obtain ⟨u, hu, u_degree_bound, h_u_fourth_bound⟩ : ∃ u, uniform_card_and_degree (n + 2) u ∧
      degree_shifted_by_twist (C.twist_shift (q + 2) m) u ∧ C.apply_diff_matrix (q + 1) u = alternating_sum_over_subsets e₁ := by
    by_cases hr : n + 2 ≤ Fintype.card ι
    · refine hloc ι B C q d₀ (hex hr) (n + 2) m _ (by omega) (h_diff_result.1 he₁) (h_diff_result.2 h_lift_prop) ?_
      rw [(hcomm ι B C q).1, lift_result_2, ← hce, iterated_deriv_eq]
    · refine ⟨0, ⟨fun J h => absurd rfl h, fun J l a ha => by simp at ha⟩,
        fun J l a ha => by simp at ha, ?_⟩
      funext J
      by_contra left_kernel_of_one_minus_eps
      have := (h_diff_result.1 he₁).card_eq J (Ne.symm (by simpa [apply_diff_matrix] using left_kernel_of_one_minus_eps))
      have := J.card_le_univ
      omega
  obtain ⟨b', f', hb', reduce_poly_identity, -, -, h_last_15⟩ := reduce_polynomial_identity_to_S e₁ u he₁ h_lift_prop hu h_u_fourth_bound.symm
  have h_finset_poly_bound : alternating_sum_over_subsets (c - C.apply_diff_matrix q b') = 0 := by
    rw [nat_degree_sub, ← (hcomm ι B C q).1, hce, ← lift_result_2, h_last_15, (hcomm ι B C q).2.2,
      (hcomm ι B C q).2.1, add_sub_cancel_left]
  obtain ⟨b, hb, b_is_homogeneous, hbc⟩ := h_flatness ι B _ n (C.twist_shift q m) _
    (hc.sub_2 ((hact ι B C q n m b').1 hb')) (hch.sub_2 ((hact ι B C q n m b').2 reduce_poly_identity)) h_finset_poly_bound
    (fun h => by omega)
  exact ⟨b, b', hb, b_is_homogeneous, hb', reduce_poly_identity, by rw [hbc, sub_add_cancel]⟩

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
