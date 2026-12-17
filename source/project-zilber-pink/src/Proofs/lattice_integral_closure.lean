import Proofs.frobenius_valuation_index
import Proofs.valuation_integral_membership

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.lattice_integral_closure
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.cell_lifting_data.T

theorem transpose_2 {G B : Type} [Group G] [Fintype G] [CommRing B] [MulSemiringAction G B] (Q : Ideal B) [hQ : Q.IsPrime]
    (n : (Nat.card G : B) ∉ Q) (t : B) (h : ∀ g : G, (∀ b, g • b ∈ Q ↔ b ∈ Q) → g • t - t ∈ Q) :
    ∃ a c : B, (∀ g : G, g • a = a) ∧ (∀ g : G, g • c = c) ∧ c ∉ Q ∧ c * t - a ∈ Q := by
  classical
  let D : Subgroup G :=
    { carrier := {g | ∀ b, g • b ∈ Q ↔ b ∈ Q}
      mul_mem' := fun {g g'} a a' b => by rw [mul_smul, a, a']
      one_mem' := fun b => by rw [one_smul]
      inv_mem' := fun {g} a b => by rw [← a, smul_inv_smul] }
  have ex : ∀ g : G, ∃ u, u ∉ Q ∧ (g ∉ D → g • u ∈ Q) := fun g => by
    by_cases k : g ∈ D
    · exact ⟨1, (Ideal.ne_top_iff_one Q).1 hQ.ne_top, fun k' => (k' k).elim⟩
    by_contra z
    have integer_matrix_one : ∀ b, g • b ∈ Q → b ∈ Q := fun b a => by_contra fun a' => z ⟨b, a', fun _ => a⟩
    have total_scale : ∀ (j : ℕ) b, g ^ j • b ∈ Q → b ∈ Q := fun j => by
      induction j with
      | zero => intro b a; rwa [pow_zero, one_smul] at a
      | succ j ih => intro b a; rw [pow_succ', mul_smul] at a; exact ih b (integer_matrix_one _ a)
    refine k fun b => ⟨integer_matrix_one b, fun a => total_scale (orderOf g - 1) _ ?_⟩
    rwa [← mul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one, one_smul]
  choose u u1 double_submodule_via_product using ex
  have p_is_nonunit : ∀ {ι : Type} [Fintype ι] (f : ι → B), (∀ i, f i ∉ Q) → ∏ i, f i ∉ Q := fun f k a =>
    let ⟨i, _, b⟩ := Ideal.IsPrime.prod_mem_iff.1 a; k i b
  let v : B := ∏ δ : D, δ.1 • ∏ g, u g
  have v0 : v ∉ Q := p_is_nonunit _ fun δ k => p_is_nonunit u u1 ((δ.2 _).1 k)
  have v1 : ∀ g ∈ D, g • v = v := fun g k => by
    rw [Finset.smul_prod']
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, k⟩ : D)) _ _ fun δ => (mul_smul _ _ _).symm
  have v2 : ∀ g, g ∉ D → g • v ∈ Q := fun g k => by
    rw [Finset.smul_prod']
    refine Ideal.IsPrime.prod_mem_iff.2 ⟨1, Finset.mem_univ _, ?_⟩
    rw [OneMemClass.coe_one, one_smul, Finset.smul_prod']
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨g, Finset.mem_univ _, double_submodule_via_product g k⟩
  have inv_apply_2 : ∀ (b : B) (g : G), g • ∑ g' : G, g' • b = ∑ g' : G, g' • b := fun b g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun δ => (mul_smul _ _ _).symm
  refine ⟨∑ g : G, g • (v * t), ∑ g : G, g • v, inv_apply_2 _, inv_apply_2 _, fun k => ?_, ?_⟩
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ D),
      Q.add_mem_iff_left (sum_mem fun g a => v2 g (Finset.mem_filter.1 a).2),
      Finset.sum_congr rfl fun g a => v1 g (Finset.mem_filter.1 a).2, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at k
    obtain ⟨j, e⟩ := D.card_subgroup_dvd_card
    exact n (by rw [e, Nat.cast_mul]; exact Q.mul_mem_right _ ((hQ.mem_or_mem k).resolve_right v0))
  · rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun g _ => ?_
    rw [smul_mul', ← mul_sub]
    by_cases k : g ∈ D
    · exact Q.mul_mem_left _ (by rw [← neg_sub]; exact neg_mem (h g k))
    · exact Q.mul_mem_right _ (v2 g k)

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {A : Subgroup T.G}
  {w : ValuationSubring T.Ω} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {p : ℕ}

theorem lift_to_extended_index (h : m.good_function_structure_probabilistic_independence_bounds V K π s p) (hp : p.Prime) (u : m.height_bound_system V w) (l : m.OpSubgroupStructure A) (n : ¬ p ∣ A.relIndex m.Γ) (t : m.B V A)
    {f f' : T.R} (a : f ∈ T.span_implies m.Γ) (a' : f' ∈ T.span_implies m.Γ) (f_i_nonzero : f' ≠ 0) (k : w.valuation (T.ι t.1 ^ p - T.ι f / T.ι f') < 1) :
    ∃ b ∈ T.span_implies m.Γ, ∃ c ∈ T.span_implies m.Γ, w.valuation (T.ι t.1 - T.ι b / T.ι c) < 1 := by
  obtain ⟨G, _, _, _, q, qs, -, cd, ac⟩ := l.diophantine_union V
  obtain ⟨Q, hQ, mQ⟩ := u.exists_commute A
  have h_spec_map_eq_2 : ∀ b : m.B V A, T.ι b.1 ∈ w := fun b => u.int (m.mem_B_iff_mem_Galois_and_integral.1 b.2).2
  have h_local : (p : m.B V A) ∈ Q := (mQ _).2 (by simpa using (u.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap (p : algebraic_closure_Q_in_C)).2 (by simpa using h.div_p_in_V.1))
  have h_size_bound_9 : (Nat.card G : m.B V A) ∉ Q := fun z => by
    obtain ⟨x, y, e⟩ := Nat.Coprime.cast (R := m.B V A) ((hp.coprime_iff_not_dvd (n := Nat.card G)).2 (cd ▸ n))
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (e ▸ add_mem (Q.mul_mem_left _ h_local) (Q.mul_mem_left _ z)))
  obtain ⟨c, hc, r, hr, c1, e⟩ := h.unit_avoidance_subset le_rfl u a a' f_i_nonzero (by
    have := sub_mem (pow_mem (h_spec_map_eq_2 t) p) ((w.valuation_le_one_iff _).1 k.le)
    rwa [sub_sub_cancel] at this)
  have up : ∀ y ∈ m.B V m.Γ, ∃ y' : m.B V A, y'.1 = y ∧ ∀ g : G, g • y' = y' := fun y z =>
    ⟨⟨y, m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g x => (m.mem_B_iff_mem_Galois_and_integral.1 z).1 g (l.le x), (m.mem_B_iff_mem_Galois_and_integral.1 z).2⟩⟩, rfl, fun g => by
      obtain ⟨g, rfl⟩ := qs g
      rw [ac]; exact Subtype.ext ((m.mem_B_iff_mem_Galois_and_integral.1 z).1 g g.2)⟩
  obtain ⟨c, rfl, c2⟩ := up c hc
  obtain ⟨r, rfl, r2⟩ := up r hr
  have i0 : T.ι f' ≠ 0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 f_i_nonzero
  have matrix_right_inverse : c * t ^ p - r ∈ Q := (mQ _).2 (by
    have e' := congrArg T.ι e
    rw [map_mul, map_mul] at e'
    have : T.ι (c * t ^ p - r).1 = T.ι c.1 * (T.ι t.1 ^ p - T.ι f / T.ι f') := by
      rw [mul_sub, ← mul_div_assoc, e', mul_div_cancel_right₀ _ i0]; simp
    rwa [this, map_mul, c1, one_mul])
  obtain ⟨b, d, k_leq_R_bound, d2, d0, matrix_left_inverse⟩ := transpose_2 Q h_size_bound_9 t fun g z => by
    have matrix_left_inverse := (z _).2 matrix_right_inverse
    rw [smul_sub, smul_mul', smul_pow', c2, r2] at matrix_left_inverse
    have unit_shift_lemma := sub_mem matrix_left_inverse matrix_right_inverse
    rw [sub_sub_sub_cancel_right, ← mul_sub] at unit_shift_lemma
    have pair_four_eq_neg_2 := (hQ.mem_or_mem unit_shift_lemma).resolve_left fun y => ((mQ _).1 y).ne c1
    have K_difference_in_span : (p : m.B V A) ∣ (g • t - t + t) ^ p - (g • t - t) ^ p - t ^ p := by
      obtain ⟨y, e⟩ := exists_add_pow_prime_eq hp (g • t - t) t
      rw [e, add_assoc, add_sub_cancel_left, add_sub_cancel_left]
      simp only [mul_assoc, dvd_mul_right]
    rw [sub_add_cancel] at K_difference_in_span
    have bounded_isotropic_set_cardinality := sub_mem pair_four_eq_neg_2 (Q.mem_of_dvd K_difference_in_span h_local)
    exact hQ.mem_of_pow_mem p (by convert bounded_isotropic_set_cardinality using 1; ring)
  have bounded_of_succ : ∀ y : m.B V A, (∀ g : G, g • y = y) → y.1 ∈ T.span_implies m.Γ := fun y z g x =>
    congrArg Subtype.val ((ac ⟨g, x⟩ y).symm.trans (z _))
  have d1 : w.valuation (T.ι d.1) = 1 := (unit_mul_mem_iff w (h_spec_map_eq_2 d)).2 (mt (mQ d).2 d0)
  have d3 : T.ι d.1 ≠ 0 := fun z => by simp [z] at d1
  refine ⟨_, bounded_of_succ b k_leq_R_bound, _, bounded_of_succ d d2, ?_⟩
  have : T.ι t.1 - T.ι b.1 / T.ι d.1 = T.ι (d * t - b).1 / T.ι d.1 := by
    rw [eq_div_iff d3, sub_mul, div_mul_cancel₀ _ d3, mul_comm]; simp
  rw [this, map_div₀, d1, div_one]
  exact (mQ _).1 matrix_left_inverse

theorem alg_equiv_maps_lattice_to_integral_closure (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) {f : T.R} (a : f ∈ T.span_implies m.Γ) : T.ι (Φ f) ∈ morphism_data_spectral_diophantine_framework T ⊤ (twist_unit m Φ) :=
  m.infl_bound_via_A (V := ⊤) (K := ⊤) (S := (morphism_data_spectral_diophantine_framework T ⊤ (twist_unit m Φ)).toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
    (fun c k => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨k, trivial⟩, rfl⟩, congrArg T.ι (Φ.commutes c).symm⟩)
    (fun i => Subfield.subset_closure ⟨_, .inr ⟨i, rfl⟩, rfl⟩) (m.root_space_is_top a)
theorem integral_closure_elements_as_fractions (Φ : T.R ≃ₐ[algebraic_closure_Q_in_C] T.R) {y : T.Ω} (a : y ∈ morphism_data_spectral_diophantine_framework T K (twist_unit m Φ)) :
    ∃ f ∈ T.span_implies m.Γ, ∃ f' ∈ T.span_implies m.Γ, f' ≠ 0 ∧ y = T.ι (Φ f) / T.ι (Φ f') := by
  obtain ⟨b, hb, c, hc, rfl⟩ := Subfield.mem_closure_iff.1 a
  have le : Subring.closure (T.ι '' ((T.ring_hom_agreement_on_vanishing_elements ⊤ K : Set T.R) ∪ twist_unit m Φ)) ≤ (symplectic_structure m.Γ).toSubring.map (T.ι.comp (Φ : T.R →+* T.R)) :=
    Subring.closure_le.2 (by
      rintro _ ⟨_, (⟨c, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      exacts [⟨_, (symplectic_structure m.Γ).algebraMap_mem c, congrArg T.ι (Φ.commutes c)⟩, ⟨_, m.z_in_gamma_invariant i, rfl⟩])
  obtain ⟨f, k, rfl⟩ := le hb
  obtain ⟨f', k', rfl⟩ := le hc
  by_cases z : f' = 0
  · exact ⟨0, (symplectic_structure m.Γ).zero_mem, 1, (symplectic_structure m.Γ).one_mem, one_ne_zero, by simp [z]⟩
  · exact ⟨f, k, f', k', z, rfl⟩

theorem bounded_div_instance (ins : triple_iterated_tower_condition) (tag_of : subring_containment_property) : valuation_bound_under_galois := by
  intro T m m' V p s g Φ x cr sl N o fiber_norm_scaling matrix_conjugate
  by_contra n
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := ins T m m' V p s g Φ cr
  obtain ⟨w, u', integer_matrix_one⟩ := iterate_three_eq_compose x sl
  obtain ⟨u, theta_log_map⟩ := inv_gamma_mul_eq_one w u' integer_matrix_one
  obtain ⟨hp, K, π, s', -, h⟩ := cr.h_mu_property.2.2.1
  have l : m'.OpSubgroupStructure (N ⊓ m'.Γ) := ⟨(T.up N o).2.1 _ m'.op.1, inf_le_right, by rwa [Subgroup.inf_subgroupOf_right]⟩
  have pb : ∀ y f, T.ev y (Φ.symm f) = T.ev (g⁻¹ • s⁻¹ • y) f := fun y f => by
    have := cr.pb.1 (g⁻¹ • s⁻¹ • y) (Φ.symm f)
    rw [Φ.apply_symm_apply, smul_inv_smul, smul_inv_smul] at this
    exact this.symm
  have fx : ∀ i, Φ.symm (m.z i) ∈ T.span_implies (N ⊓ m'.Γ) := fun i γ a => ev_eq_implies_f_eq_f fun y => by
    rw [rho_ev_commute, pb, pb]
    conv_rhs => rw [← m.z_in_gamma_invariant i _ (matrix_conjugate γ a.1 a.2), rho_ev_commute]
    rw [← T.mapped_G_satisfies_condition]
    simp only [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
  have ex : ∀ f, (T.ext Φ.toRingEquiv).toRingHom (T.ι f) = T.ι (Φ f) := fun f => ext_iota_commutes _ f
  obtain ⟨K₁, π₁, r₁, -⟩ := tag_of.1 T V p _ hp h.div_p_in_V.1 theta_log_map 0 Fin.elim0 Fin.elim0 fun i => i.elim0
  have H : ∀ i, ∃ y ∈ morphism_data_spectral_diophantine_framework T ⊤ (twist_unit m' Φ), w.valuation (T.ι (m.z i) - y) < 1 := fun i => by
    obtain ⟨a, ha, k⟩ := r₁.2.1 (T.ι (m.z i)) (Subfield.subset_closure ⟨_, .inr (.inr ⟨i, rfl⟩), rfl⟩) (u (one_point_measure_def m V i)).1
    obtain ⟨f, hf, f', hf', f_i_nonzero, rfl⟩ := integral_closure_elements_as_fractions Φ ha
    obtain ⟨b, hb, c, hc, k'⟩ := lift_to_extended_index h hp u' l (by rwa [Subgroup.inf_relIndex_right]) ⟨_, m'.mem_B_iff_mem_Galois_and_integral.2 ⟨fx i, i_two_ge_one i⟩⟩ hf hf' f_i_nonzero
      (by rwa [make_tuple, valuation_lt_one_iff_comap_valuation_lt_one, map_sub, map_pow, map_div₀, ex, ex, ex, Φ.apply_symm_apply])
    rw [make_tuple, valuation_lt_one_iff_comap_valuation_lt_one, map_sub, map_div₀, ex, ex, ex, Φ.apply_symm_apply] at k'
    exact ⟨_, div_mem (alg_equiv_maps_lattice_to_integral_closure Φ hb) (alg_equiv_maps_lattice_to_integral_closure Φ hc), k'⟩
  choose y one_le_y_x y2 using H
  obtain ⟨K₂, π₂, r₂, h_zero_set_cover⟩ := tag_of.1 T V p _ hp h.div_p_in_V.1 theta_log_map _ (fun _ => twist_unit m' Φ) (fun j => y ((Fintype.equivFin m.κ).symm j))
    fun j => one_le_y_x _
  obtain ⟨b, hb⟩ := r₂.2.2
  exact (y2 b).not_ge (hb _ (by simpa using h_zero_set_cover (Fintype.equivFin m.κ b)))

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.lattice_integral_closure
