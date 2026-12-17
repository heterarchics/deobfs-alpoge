import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Equiv

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
open _root_.bounded_height_framework.height_bound_conjectures_2.Order _root_.bounded_height_framework.height_bound_conjectures_2.group_cocycle_and_valuation_axioms

private theorem perm_eq_id_of_full_fixed_points {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) = k) : τ = 1 := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by obtain ⟨v, rfl⟩ := Quot.exists_rep c; exact ⟨v, Finset.mem_univ _, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin]
      rw [← Nat.card_eq_fintype_card]
      omega)
  exact Equiv.ext fun v => (hinj (Finset.mem_univ (τ v)) (Finset.mem_univ v)
    (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl))).trans (Perm.one_apply v).symm

private theorem perm_eq_swap_of_k_minus_one_classes {k : ℕ} (τ : Perm (Fin k))
    (h : Nat.card (Quot fun v w => τ v = w) + 1 = k) : ∃ p q, p ≠ q ∧ τ = swap p q := by
  classical
  let _ : Fintype (Quot fun v w : Fin k => τ v = w) := Fintype.ofFinite _
  obtain ⟨p, hp⟩ : ∃ p, τ p ≠ p := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have hbij : Function.Bijective (Quot.mk (fun v w : Fin k => τ v = w)) := by
      refine ⟨fun v w hvw => ?_, Quot.mk_surjective⟩
      have hgen := Quot.eqvGen_exact hvw
      clear hvw
      induction hgen with
      | rel x y hxy => rw [← hxy, kernel_nonzero]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have := Nat.card_eq_of_bijective _ hbij
    rw [Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin] at this
    omega
  have hinj := Finset.inj_on_of_surj_on_of_card_le (s := Finset.univ.erase p)
    (t := (Finset.univ : Finset (Quot fun v w : Fin k => τ v = w)))
    (fun v _ => Quot.mk _ v) (fun _ _ => Finset.mem_univ _)
    (fun c _ => by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      by_cases frame_derivative_formula : v = p
      · subst frame_derivative_formula
        exact ⟨τ v, Finset.mem_erase.2 ⟨hp, Finset.mem_univ _⟩,
          Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := v) (b := τ v) rfl)⟩
      · exact ⟨v, Finset.mem_erase.2 ⟨frame_derivative_formula, Finset.mem_univ _⟩, rfl⟩)
    (by
      simp only [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ _)]
      rw [← Nat.card_eq_fintype_card]
      omega)
  have hfix : ∀ w, w ≠ p → τ w ≠ p → τ w = w := fun w hw h_mul_vec_eq_zero =>
    hinj (Finset.mem_erase.2 ⟨h_mul_vec_eq_zero, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
      (Eq.symm (Quot.sound (r := fun v w : Fin k => τ v = w) (a := w) (b := τ w) rfl))
  have hq : τ (τ p) = p := by
    by_contra kernel_nonzero
    exact hp (τ.injective (hfix (τ p) hp kernel_nonzero))
  refine ⟨p, τ p, hp.symm, Equiv.ext fun w => ?_⟩
  by_cases hw₁ : w = p
  · subst hw₁
    rw [swap_apply_left]
  by_cases hw₂ : w = τ p
  · subst hw₂
    rw [hq, swap_apply_right]
  rw [swap_apply_of_ne_of_ne hw₁ hw₂]
  exact hfix w hw₁ fun h_mul_vec_eq_zero => hw₂ (τ.injective (h_mul_vec_eq_zero.trans hq.symm))

private theorem finset_prod_eq_sorted_list_prod {n : ℕ} (P : Finset (Fin n)) (l : List (Fin n))
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ i ∈ P) : involution_of_finset P = product_eval l := by
  unfold involution_of_finset
  congr 1
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl _))
    ((List.pairwise_lt_finRange n).filter _) hl ?_
  rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (hl.imp ne_of_lt)]
  intro a
  simp [hm]

private theorem list_prod_append {n : ℕ} (l₁ l₂ : List (Fin n)) : product_eval (l₁ ++ l₂) = product_eval l₁ * product_eval l₂ := by
  simp [product_eval]

private theorem union_multiplicative {n : ℕ} (P Q : Finset (Fin n)) (h : ∀ p ∈ P, ∀ q ∈ Q, p < q) :
    involution_of_finset (P ∪ Q) = involution_of_finset P * involution_of_finset Q := by
  rw [finset_prod_eq_sorted_list_prod (P ∪ Q) ((List.finRange n).filter (· ∈ P) ++ (List.finRange n).filter (· ∈ Q)),
    list_prod_append]
  · rfl
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h a ha.2 b hb.2
  · intro i
    simp

private theorem finset_prod_empty_eq_one {n : ℕ} : involution_of_finset (∅ : Finset (Fin n)) = 1 := by
  exact finset_prod_eq_sorted_list_prod ∅ [] List.Pairwise.nil (by simp)

private theorem singleton_eq_gen {n : ℕ} (i : Fin n) : involution_of_finset {i} = gen i := by
  rw [finset_prod_eq_sorted_list_prod {i} [i] (List.pairwise_singleton _ _) (by simp)]
  simp [product_eval]

private def strip_domain_condition {k d : ℕ} (u : integral_data k d) (β : ℂ) (a b h h' : ℝ) : Prop :=
  β.re ∈ Ioo a b ∧ β.im ∈ Ioo h h' ∧ ∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → is_wth_power_form u x t

private theorem exists_strict_upper_bound (F : Set ℝ) (hF : F.Finite) (x : ℝ) :
    ∃ δ > 0, ∀ y ∈ F, |y - x| < δ → y = x := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hF.sdiff (t := {x})).isClosed.isOpen_compl x (by simp)
  refine ⟨δ, hδ, fun y hy hyx => ?_⟩
  by_contra kernel_nonzero
  exact hball (by simpa [Real.dist_eq] using hyx) ⟨hy, kernel_nonzero⟩

private theorem degree_uniqueness {k d : ℕ} {u : integral_data k d} {β : ℂ} {m n : ℕ} (hm : u.local_component_count β m)
    (hn : u.local_component_count β n) : m = n := by
  unfold integral_data.local_component_count at hm hn
  obtain ⟨r, hr1, norm_inv_two_real_le_one⟩ := (hm.and hn).exists
  exact hr1.symm.trans norm_inv_two_real_le_one

private theorem monodromy_trivial_when_im_above {k d : ℕ} (hC : frame_multiplicativity_continuity) (hk : 0 < k) (S : Frame k d) (u : integral_data k d)
    {a b h : ℝ} (hadm : ext_is_good u a b h) (h_generic : ∀ T : ℂ, ¬(u.F T).Separable → T.re ∈ Icc a b → h < T.im) :
    S.M u a b h = 1 := by
  obtain ⟨g, hg, hgh⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have hreg : ∀ x ∈ Icc a b, ∀ t ≤ h, is_wth_power_form u x t := by
    intro x hx t ht
    by_contra hs
    exact absurd (h_generic ⟨x, t⟩ hs hx) (not_lt.2 ht)
  have local_covering_condition : ext_is_good u a b g := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx g hgh⟩
  rw [(hC k d S u a b g hk local_covering_condition).2.1 h hgh (fun x hx t ht => hreg x hx t ht.2)]
  exact hg a b local_covering_condition

private theorem exists_valid_strip_around_point {k d : ℕ} (u : integral_data k d) (hfin : {T | ¬(u.F T).Separable}.Finite) (β : ℂ) :
    ∃ a b h h', strip_domain_condition u β a b h h' := by
  obtain ⟨δ₁, hδ₁, hg₁⟩ := exists_strict_upper_bound (Complex.re '' {T | ¬(u.F T).Separable}) (hfin.image _) β.re
  obtain ⟨δ₂, hδ₂, hg₂⟩ := exists_strict_upper_bound (Complex.im '' ({T | ¬(u.F T).Separable} ∩ {T | T.re = β.re}))
    ((hfin.inter_of_left _).image _) β.im
  refine ⟨β.re - δ₁ / 2, β.re + δ₁ / 2, β.im - δ₂ / 2, β.im + δ₂ / 2,
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩⟩
  intro x hx t ht
  by_contra hs
  have hxr : x = β.re :=
    hg₁ x ⟨⟨x, t⟩, hs, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  rcases ht with kernel_nonzero | ⟨ht, htne⟩
  · exact kernel_nonzero hxr
  · exact htne (hg₂ t ⟨⟨x, t⟩, ⟨hs, hxr⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

private theorem monodromy_pointwise_trivial {k d : ℕ} {u : integral_data k d} {β : ℂ} {a b h h' : ℝ} (hi : strip_domain_condition u β a b h h')
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc h h') (kernel_nonzero : t ≠ β.im) : is_wth_power_form u x t :=
  hi.2.2 x hx t (by
    by_cases hxr : x = β.re
    · exact Or.inr ⟨ht, kernel_nonzero⟩
    · exact Or.inl hxr)

private theorem monodromy_admissibility_from_strip {k d : ℕ} {u : integral_data k d} {β : ℂ} {a b h h' : ℝ} (hi : strip_domain_condition u β a b h h')
    {c c' t : ℝ} (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b) (hcc : c ≤ c') (h_basis_ext : c ≠ β.re) (h_map_ne_zero_9 : c' ≠ β.re)
    (ht : t ∈ Icc h h') (kernel_nonzero : t ≠ β.im) : ext_is_good u c c' t :=
  ⟨hcc, fun s => ⟨hi.2.2 c hc s (Or.inl h_basis_ext), hi.2.2 c' hc' s (Or.inl h_map_ne_zero_9)⟩,
    fun x hx => monodromy_pointwise_trivial (x := x) hi ⟨hc.1.trans hx.1, hx.2.trans hc'.2⟩ ht kernel_nonzero⟩

private theorem valuation_invariant_on_submodule {k d : ℕ} (hC : frame_multiplicativity_continuity) (hk : 0 < k) (S : Frame k d) (u : integral_data k d)
    {β : ℂ} {a b h h' a' b' g g' : ℝ} (hi : strip_domain_condition u β a b h h') (hi' : strip_domain_condition u β a' b' g g')
    (ha : a ≤ a') (hb : b' ≤ b) (hh : h ≤ g) (hh' : g' ≤ h') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a' b' g' * (S.M u a' b' g)⁻¹ := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith [hi.1.1, hi.1.2]⟩
  have hB : b ∈ Icc a b := ⟨by linarith [hi.1.1, hi.1.2], le_rfl⟩
  have hA' : a' ∈ Icc a b := ⟨ha, by linarith [hi'.1.1, hi'.1.2]⟩
  have hB' : b' ∈ Icc a b := ⟨by linarith [hi'.1.1, hi'.1.2], hb⟩
  have hg : g ∈ Icc h h' := ⟨hh, by linarith [hi'.2.1.1, hi'.2.1.2]⟩
  have hg' : g' ∈ Icc h h' := ⟨by linarith [hi'.2.1.1, hi'.2.1.2], hh'⟩
  have hv₁ : S.M u a b g = S.M u a b h :=
    (hC k d S u a b h hk (monodromy_admissibility_from_strip hi hA hB hA.2 hi.1.1.ne hi.1.2.ne'
      ⟨le_rfl, by linarith [hi.2.1.1, hi.2.1.2]⟩ hi.2.1.1.ne)).2.1 g hh
      (fun x hx t ht => monodromy_pointwise_trivial hi hx ⟨ht.1, ht.2.trans hg.2⟩ (lt_of_le_of_lt ht.2 hi'.2.1.1).ne)
  have hv₂ : S.M u a b h' = S.M u a b g' :=
    (hC k d S u a b g' hk (monodromy_admissibility_from_strip hi hA hB hA.2 hi.1.1.ne hi.1.2.ne' hg'
      hi'.2.1.2.ne')).2.1 h' hh'
      (fun x hx t ht => monodromy_pointwise_trivial hi hx ⟨hg'.1.trans ht.1, ht.2⟩ (lt_of_lt_of_le hi'.2.1.2 ht.1).ne')
  have hcomp : ∀ t ∈ Icc h h', t ≠ β.im → S.M u a b t = S.M u a' b' t := by
    intro t ht kernel_nonzero
    have hab' : a' ≤ b' := by linarith [hi'.1.1, hi'.1.2]
    have e₁ := (hC k d S u a a' t hk (monodromy_admissibility_from_strip hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht kernel_nonzero)).1 b'
      (monodromy_admissibility_from_strip hi hA' hB' hab' hi'.1.1.ne hi'.1.2.ne' ht kernel_nonzero)
    have e₂ := (hC k d S u a b' t hk (monodromy_admissibility_from_strip hi hA hB' (ha.trans hab') hi.1.1.ne hi'.1.2.ne' ht kernel_nonzero)).1 b
      (monodromy_admissibility_from_strip hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht kernel_nonzero)
    have o₁ : S.M u a a' t = 1 :=
      monodromy_trivial_when_im_above hC hk S u (monodromy_admissibility_from_strip hi hA hA' ha hi.1.1.ne hi'.1.1.ne ht kernel_nonzero)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hT.1, hT.2.trans hA'.2⟩ T.im
          (Or.inl (lt_of_le_of_lt hT.2 hi'.1.1).ne)) hs
    have o₂ : S.M u b' b t = 1 :=
      monodromy_trivial_when_im_above hC hk S u (monodromy_admissibility_from_strip hi hB' hB hb hi'.1.2.ne' hi.1.2.ne' ht kernel_nonzero)
        fun T hs hT => absurd (hi.2.2 T.re ⟨hB'.1.trans hT.1, hT.2⟩ T.im
          (Or.inl (lt_of_lt_of_le hi'.1.2 hT.1).ne')) hs
    rw [e₂, e₁, o₁, o₂, one_mul, mul_one]
  rw [hv₂, ← hv₁, hcomp g hg hi'.2.1.1.ne, hcomp g' hg' hi'.2.1.2.ne']

private theorem monodromy_ratio_independent_of_strip {k d : ℕ} (hC : frame_multiplicativity_continuity) (hk : 0 < k) (S : Frame k d) (u : integral_data k d)
    {β : ℂ} {a b h h' a₂ b₂ h₂ h₂' : ℝ} (hi₁ : strip_domain_condition u β a b h h') (hi₂ : strip_domain_condition u β a₂ b₂ h₂ h₂') :
    S.M u a b h' * (S.M u a b h)⁻¹ = S.M u a₂ b₂ h₂' * (S.M u a₂ b₂ h₂)⁻¹ := by
  have hi₃ : strip_domain_condition u β (max a a₂) (min b b₂) (max h h₂) (min h' h₂') := by
    refine ⟨⟨max_lt hi₁.1.1 hi₂.1.1, lt_min hi₁.1.2 hi₂.1.2⟩, ⟨max_lt hi₁.2.1.1 hi₂.2.1.1,
      lt_min hi₁.2.1.2 hi₂.2.1.2⟩, fun x hx t ht => hi₁.2.2 x ⟨(le_max_left _ _).trans hx.1,
        hx.2.trans (min_le_left _ _)⟩ t ?_⟩
    rcases ht with kernel_nonzero | ⟨ht, htne⟩
    · exact Or.inl kernel_nonzero
    · exact Or.inr ⟨⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩, htne⟩
  rw [valuation_invariant_on_submodule hC hk S u hi₁ hi₃ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _),
    valuation_invariant_on_submodule hC hk S u hi₂ hi₃ (le_max_right _ _) (min_le_right _ _) (le_max_right _ _)
      (min_le_right _ _)]

private theorem monodromy_formula_via_sym2_at_point {k d : ℕ} (hW : cocycle_action_axioms) (hC : frame_multiplicativity_continuity) (hk : 0 < k) (R : braid_monodromy_data (d + 2))
    (S : Frame k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (bounded_integral_power_and_root : ∀ i, ¬(u.1.F (R.y u.valid_frame_to_embedding i)).Separable)
    (hε : ∀ i a b h h', strip_domain_condition u.1 (R.y u.valid_frame_to_embedding i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = rmk_dual (ε i))
    (house_one_le_one_house_function_and_theta_polynomials : ∀ β : ℂ, (∀ i, β ≠ R.y u.valid_frame_to_embedding i) → ∀ a b h h', strip_domain_condition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b x h : ℝ} (hadm : ext_is_good u.1 a b h) (hx : x ∈ Ioo a b)
    (hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → T.re = x) (v : Fin k) :
    S.M u.1 a b h v = transport_vertex ε v (involution_of_finset (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have h_pair_update_cost_eq : ∀ w, transport_vertex ε w 1 = w := fun w => (hW d (Fin k) ε w).2.1
  have cost_bounds_compose : ∀ w g g', transport_vertex ε w (g * g') = transport_vertex ε (transport_vertex ε w g) g' :=
    fun w g g' => (((hW d (Fin k) ε w).2.2.2.2 g).1 g').1
  have h_perm_cost_eq_rmk : ∀ w i, transport_vertex ε w (gen i) = rmk_dual (ε i) w := fun w i => ((hW d (Fin k) ε w).2.2.2.1 i).1
  have hinj : Function.Injective (R.y u.valid_frame_to_embedding) := fun i j hij =>
    (R.sorted u.valid_frame_to_embedding).injective (by simp [hij])
  have hlt : ∀ i j, (R.y u.valid_frame_to_embedding i).re = (R.y u.valid_frame_to_embedding j).re → (R.y u.valid_frame_to_embedding i).im < (R.y u.valid_frame_to_embedding j).im →
      i < j := fun i j hasFDeriv_re_of_hasDerivAt hasFDeriv_im_of_hasDerivAt =>
    (R.sorted u.valid_frame_to_embedding).lt_iff_lt.1 (Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩))
  have hmem : ∀ i (O : Set ℂ), i ∈ R.at u O ↔ R.y u.valid_frame_to_embedding i ∈ O := fun i O => by simp [braid_monodromy_data.at]
  have h_intro_74 : ∀ T : ℂ, is_wth_power_form u.1 T.re T.im ↔ (u.1.F T).Separable := fun T => by
    simp only [is_wth_power_form, Complex.eta]
  have re_in_interval_implies_eq_x : ∀ i, (R.y u.valid_frame_to_embedding i).re ∈ Ioo a b → (R.y u.valid_frame_to_embedding i).re = x :=
    fun i hi => hcol _ (bounded_integral_power_and_root i) (Ioo_subset_Icc_self hi)
  suffices H : ∀ n : ℕ, ∀ h : ℝ, ext_is_good u.1 a b h →
      {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.ncard = n →
      ∀ v, S.M u.1 a b h v = transport_vertex ε v (involution_of_finset (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ h hadm rfl v
  intro n
  induction n with
  | zero =>
    intro h hadm hn v
    have dim_bound_result : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h}.Finite := hfin.subset fun T hT => hT.1
    have hemp := (Set.ncard_eq_zero dim_bound_result).1 hn
    have hnot : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re = x → ¬T.im < h := fun T hT hx' hasFDeriv_im_of_hasDerivAt => by
      have : T ∈ {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} := ⟨hT, hx', hasFDeriv_im_of_hasDerivAt⟩
      rw [hemp] at this
      exact this
    have h_generic : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc a b → h < T.im := by
      intro T hT hasFDeriv_re_of_hasDerivAt
      have hx' := hcol T hT hasFDeriv_re_of_hasDerivAt
      rcases lt_trichotomy T.im h with hl | he | hg
      · exact absurd hl (hnot T hT hx')
      · have hr := hadm.2.2 T.re hasFDeriv_re_of_hasDerivAt
        rw [← he, h_intro_74] at hr
        exact absurd hr hT
      · exact hg
    rw [monodromy_trivial_when_im_above hC hk S u.1 hadm h_generic]
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [hmem, Finset.notMem_empty, iff_false, mem_ofPred_eq, not_and]
      exact fun hi => hnot _ (bounded_integral_power_and_root i) (re_in_interval_implies_eq_x i hi)
    rw [hP, finset_prod_empty_eq_one, h_pair_update_cost_eq]
    rfl
  | succ n ih =>
    intro h hadm hn v
    set C := {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < h} with h_c_def_3
    have dim_bound_result : C.Finite := hfin.subset fun T hT => hT.1
    have c_ne_top : C.Nonempty := by
      rw [← Set.ncard_pos dim_bound_result, hn]
      omega
    obtain ⟨β, h_mem_colon, h_maximal⟩ := dim_bound_result.toFinset.exists_max_image Complex.im (by simpa using c_ne_top)
    rw [Set.Finite.mem_toFinset] at h_mem_colon
    have h_im_upper_bound : ∀ T ∈ C, T.im ≤ β.im := fun T hT => h_maximal T (by simpa using hT)
    obtain ⟨h_graded_ring_cond, term_mgjxxt, quot_bound⟩ := h_mem_colon
    obtain ⟨δ, hδ, sieve_nonzero_cond⟩ := exists_strict_upper_bound (Complex.im '' {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x})
      ((hfin.subset fun T hT => hT.1).image _) β.im
    set g := β.im - δ / 2 with hg
    have deriv_adjoin : g < β.im := by linarith
    have hbelow : ∀ T ∈ C, T ≠ β → T.im < g := by
      intro T hT kernel_nonzero
      by_contra independent_on_Z
      push Not at independent_on_Z
      have hle := h_im_upper_bound T hT
      have heq : T.im = β.im := sieve_nonzero_cond _ ⟨T, ⟨hT.1, hT.2.1⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      exact kernel_nonzero (Complex.ext (by rw [hT.2.1, term_mgjxxt]) heq)
    have hiso : strip_domain_condition u.1 β a b g h := by
      refine ⟨by rw [term_mgjxxt]; exact hx, ⟨deriv_adjoin, quot_bound⟩, fun x' hx' t ht => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', t⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', t⟩ hs' hx'
      rcases ht with ht | ⟨⟨divisibility_property_for_object, h_log_height_bound_3⟩, h_good_limit_8⟩
      · exact ht (hxx.trans term_mgjxxt.symm)
      · rcases h_log_height_bound_3.lt_or_eq with h_log_height_bound_3 | h_log_height_bound_3
        · have h_analyticity_2 : (⟨x', t⟩ : ℂ) ∈ C := ⟨hs', hxx, h_log_height_bound_3⟩
          have := hbelow _ h_analyticity_2 (fun he => h_good_limit_8 (by rw [← he]; rfl))
          exact absurd divisibility_property_for_object (not_le.2 this)
        · subst h_log_height_bound_3
          exact hs (hadm.2.2 x' hx')
    have good_seq_props : ext_is_good u.1 a b g := by
      refine ⟨hadm.1, hadm.2.1, fun x' hx' => ?_⟩
      by_contra hs
      have hs' : ¬(u.1.F ⟨x', g⟩).Separable := hs
      have hxx : x' = x := hcol ⟨x', g⟩ hs' hx'
      have := sieve_nonzero_cond g ⟨⟨x', g⟩, ⟨hs', hxx⟩, rfl⟩ (by rw [abs_lt]; constructor <;> linarith)
      linarith
    have strong_kernel_prop : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g} = C \ {β} := by
      ext T
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, h_c_def_3]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, by linarith⟩, fun he => by rw [he] at h3; linarith⟩
      · rintro ⟨hT, kernel_nonzero⟩
        exact ⟨hT.1, hT.2.1, hbelow T hT kernel_nonzero⟩
    have hng : {T : ℂ | ¬(u.1.F T).Separable ∧ T.re = x ∧ T.im < g}.ncard = n := by
      rw [strong_kernel_prop, Set.ncard_sdiff_singleton_of_mem (show β ∈ C from ⟨h_graded_ring_cond, term_mgjxxt, quot_bound⟩), hn]
      simp
    have h_decomposition_7 := ih g good_seq_props hng
    have h_last_24 : S.M u.1 a b h = (S.M u.1 a b h * (S.M u.1 a b g)⁻¹) * S.M u.1 a b g :=
      (inv_mul_cancel_right _ _).symm
    have hsplit : ∀ j, R.y u.valid_frame_to_embedding j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < h} ↔
        R.y u.valid_frame_to_embedding j ∈ {T : ℂ | T.re ∈ Ioo a b ∧ T.im < g} ∨ R.y u.valid_frame_to_embedding j = β := by
      intro j
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩
        by_cases hj : R.y u.valid_frame_to_embedding j = β
        · exact Or.inr hj
        · exact Or.inl ⟨hasFDeriv_re_of_hasDerivAt, hbelow _ ⟨bounded_integral_power_and_root j, re_in_interval_implies_eq_x j hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ hj⟩
      · rintro (⟨hasFDeriv_re_of_hasDerivAt, hasFDeriv_im_of_hasDerivAt⟩ | hj)
        · exact ⟨hasFDeriv_re_of_hasDerivAt, by linarith⟩
        · rw [hj, term_mgjxxt]
          exact ⟨hx, quot_bound⟩
    by_cases sigma_component : ∃ i, β = R.y u.valid_frame_to_embedding i
    · obtain ⟨i, hi⟩ := sigma_component
      have hτ := hε i a b g h (hi ▸ hiso)
      have h_nonvanishing_17 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
          R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} ∪ {i} := by
        ext j
        rw [Finset.mem_union, Finset.mem_singleton, hmem, hmem, hsplit, hi]
        exact or_congr Iff.rfl hinj.eq_iff
      have add_order_eq_n : ∀ p ∈ R.at u {T | T.re ∈ Ioo a b ∧ T.im < g}, ∀ q ∈ ({i} : Finset (Fin (d + 2))), p < q := by
        intro p hp q hq
        rw [Finset.mem_singleton] at hq
        subst hq
        rw [hmem] at hp
        apply hlt
        · rw [re_in_interval_implies_eq_x p hp.1, ← hi, term_mgjxxt]
        · rw [← hi]
          linarith [hp.2]
      rw [h_last_24, Perm.mul_apply, hτ, h_decomposition_7, h_nonvanishing_17, union_multiplicative _ _ add_order_eq_n, singleton_eq_gen, cost_bounds_compose, h_perm_cost_eq_rmk]
    · push Not at sigma_component
      have hτ := house_one_le_one_house_function_and_theta_polynomials β sigma_component a b g h hiso
      have h_nonvanishing_17 : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = R.at u {T | T.re ∈ Ioo a b ∧ T.im < g} := by
        ext j
        rw [hmem, hmem, hsplit]
        exact or_iff_left (fun hj => sigma_component j hj.symm)
      rw [h_last_24, hτ, one_mul, h_decomposition_7, h_nonvanishing_17]

private theorem monodromy_formula_via_sym2 {k d : ℕ} (hW : cocycle_action_axioms) (hC : frame_multiplicativity_continuity) (hk : 0 < k) (R : braid_monodromy_data (d + 2))
    (S : Frame k (d + 2)) (u : good_function_structure_probabilistic_independence_bounds k (d + 2)) (ε : Fin (d + 2) → Sym2 (Fin k))
    (bounded_integral_power_and_root : ∀ i, ¬(u.1.F (R.y u.valid_frame_to_embedding i)).Separable)
    (hε : ∀ i a b h h', strip_domain_condition u.1 (R.y u.valid_frame_to_embedding i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = rmk_dual (ε i))
    (house_one_le_one_house_function_and_theta_polynomials : ∀ β : ℂ, (∀ i, β ≠ R.y u.valid_frame_to_embedding i) → ∀ a b h h', strip_domain_condition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1)
    (hfin : {T | ¬(u.1.F T).Separable}.Finite) {a b h : ℝ} (hadm : ext_is_good u.1 a b h) (v : Fin k) :
    S.M u.1 a b h v = transport_vertex ε v (involution_of_finset (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) := by
  have homogeneous_submodule_as_span : ∀ T : ℂ, ¬(u.1.F T).Separable → ∀ x t : ℝ, x = T.re → t = T.im → ¬is_wth_power_form u.1 x t := by
    rintro T hT x t rfl rfl hr
    exact hT (by simpa [is_wth_power_form] using hr)
  have h_finite_nonsep : ∀ b : ℝ, {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Finite := fun b =>
    (hfin.image Complex.re).subset (by rintro x ⟨-, T, hT, rfl⟩; exact ⟨T, hT, rfl⟩)
  suffices H : ∀ n : ℕ, ∀ b, ext_is_good u.1 a b h →
      {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.ncard = n →
      ∀ v, S.M u.1 a b h v = transport_vertex ε v (involution_of_finset (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h})) from
    H _ b hadm rfl v
  intro n
  induction n with
  | zero =>
    intro b hadm hn v
    have hempty := (Set.ncard_eq_zero (h_finite_nonsep b)).1 hn
    have hnone : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∉ Ioo a b := fun T hT hx =>
      (Set.eq_empty_iff_forall_notMem.1 hempty) T.re ⟨hx, T, hT, rfl⟩
    have hM : S.M u.1 a b h = 1 := by
      apply monodromy_trivial_when_im_above hC hk S u.1 hadm
      intro T hT hx
      exfalso
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact homogeneous_submodule_as_span T hT a T.im h1 rfl (hadm.2.1 T.im).1
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact homogeneous_submodule_as_span T hT b T.im h2.symm rfl (hadm.2.1 T.im).2
      exact hnone T hT ⟨h1, h2⟩
    have hP : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} = ∅ := by
      ext i
      simp only [braid_monodromy_data.at, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        mem_ofPred_eq]
      exact fun hi => hnone _ (bounded_integral_power_and_root i) hi.1
    rw [hM, hP, finset_prod_empty_eq_one, (hW d (Fin k) ε v).2.1]
    rfl
  | succ n ih =>
    intro b hadm hn v
    have kernel_nonzero : {x | x ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨x, x_eq_phi_zero, h_max_image_2⟩ := Set.exists_max_image _ id (h_finite_nonsep b) kernel_nonzero
    have hxab : x ∈ Ioo a b := x_eq_phi_zero.1
    obtain ⟨δ, hδ, sieve_nonzero_cond⟩ := exists_strict_upper_bound (Complex.re '' {T | ¬(u.1.F T).Separable}) (hfin.image _) x
    set c := x - min δ (x - a) / 2 with hc
    have hm1 := min_le_left δ (x - a)
    have exponential_inverse_for_level_two := min_le_right δ (x - a)
    have m_ge_three : 0 < min δ (x - a) := lt_min hδ (by linarith [hxab.1])
    have hac : a < c := by linarith
    have hcx : c < x := by linarith
    have h_result_5 : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ≠ c := by
      intro T hT he
      have := sieve_nonzero_cond T.re ⟨T, hT, rfl⟩ (by rw [he, abs_lt]; constructor <;> linarith)
      linarith
    have h_valuation_cond_7 : ∀ t, is_wth_power_form u.1 c t := fun t => by
      by_contra hr
      exact h_result_5 ⟨c, t⟩ hr rfl
    have hadm₁ : ext_is_good u.1 a c h := ⟨hac.le, fun t => ⟨(hadm.2.1 t).1, h_valuation_cond_7 t⟩,
      fun x' hx' => hadm.2.2 x' ⟨hx'.1, hx'.2.trans (hcx.le.trans hxab.2.le)⟩⟩
    have hadm₂ : ext_is_good u.1 c b h := ⟨(hcx.trans hxab.2).le, fun t => ⟨h_valuation_cond_7 t, (hadm.2.1 t).2⟩,
      fun x' hx' => hadm.2.2 x' ⟨hac.le.trans hx'.1, hx'.2⟩⟩
    have hcomp : S.M u.1 a b h = S.M u.1 c b h * S.M u.1 a c h :=
      (hC k (d + 2) S u.1 a c h hk hadm₁).1 b hadm₂
    have hcol : ∀ T : ℂ, ¬(u.1.F T).Separable → T.re ∈ Icc c b → T.re = x := by
      intro T hT hasFDeriv_re_of_hasDerivAt
      have h_re_diff_le_norm : T.re ≠ b := fun he => homogeneous_submodule_as_span T hT b T.im he.symm rfl (hadm.2.1 T.im).2
      have hle : T.re ≤ x := h_max_image_2 _ ⟨⟨hac.trans_le hasFDeriv_re_of_hasDerivAt.1, lt_of_le_of_ne hasFDeriv_re_of_hasDerivAt.2 h_re_diff_le_norm⟩, T, hT, rfl⟩
      exact sieve_nonzero_cond T.re ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith [hasFDeriv_re_of_hasDerivAt.1])
    have h_set_eq_singleton : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} =
        {x' | x' ∈ Ioo a b ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'} \ {x} := by
      ext y
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, mem_Ioo]
      constructor
      · rintro ⟨hy, hT⟩
        exact ⟨⟨⟨hy.1, by linarith [hxab.2]⟩, hT⟩, by linarith⟩
      · rintro ⟨⟨hy, T, hT, rfl⟩, kernel_nonzero⟩
        refine ⟨⟨hy.1, ?_⟩, T, hT, rfl⟩
        by_contra h_smul_eq_2
        replace h_smul_eq_2 := not_lt.1 h_smul_eq_2
        have hle : T.re ≤ x := h_max_image_2 _ ⟨hy, T, hT, rfl⟩
        exact kernel_nonzero (sieve_nonzero_cond _ ⟨T, hT, rfl⟩ (by rw [abs_lt]; constructor <;> linarith))
    have hnc : {x' | x' ∈ Ioo a c ∧ ∃ T : ℂ, ¬(u.1.F T).Separable ∧ T.re = x'}.ncard = n := by
      rw [h_set_eq_singleton, Set.ncard_sdiff_singleton_of_mem x_eq_phi_zero, hn]
      rfl
    have hsplit : R.at u {T | T.re ∈ Ioo a b ∧ T.im < h} =
        R.at u {T | T.re ∈ Ioo a c ∧ T.im < h} ∪ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h} := by
      ext i
      simp only [braid_monodromy_data.at, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
        mem_Ioo]
      have kernel_nonzero := h_result_5 _ (bounded_integral_power_and_root i)
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rcases lt_or_gt_of_ne kernel_nonzero with h4 | h4
        · exact Or.inl ⟨⟨h1, h4⟩, h3⟩
        · exact Or.inr ⟨⟨h4, h2⟩, h3⟩
      · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨⟨h1, h2.trans (hcx.trans hxab.2)⟩, h3⟩
        · exact ⟨⟨hac.trans h1, h2⟩, h3⟩
    have hlt : ∀ p ∈ R.at u {T | T.re ∈ Ioo a c ∧ T.im < h}, ∀ q ∈ R.at u {T | T.re ∈ Ioo c b ∧ T.im < h},
        p < q := by
      intro p hp q hq
      simp only [braid_monodromy_data.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo] at hp hq
      apply (R.sorted u.valid_frame_to_embedding).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (hp.1.2.trans hq.1.1))
    rw [hcomp, Perm.mul_apply, ih c hadm₁ hnc v,
      monodromy_formula_via_sym2_at_point hW hC hk R S u ε bounded_integral_power_and_root hε house_one_le_one_house_function_and_theta_polynomials hfin hadm₂ ⟨hcx, hxab.2⟩ hcol, hsplit, union_multiplicative _ _ hlt,
      (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1]

theorem main_result_root_continuation_monodromy_2 : valuation_subring_covering_frame_winding_imply_ramification_existence := by
  intro hP hPl hC hO k d R S u hk
  have hW : cocycle_action_axioms := hP.apply_swaps_along_list
  have hU := (hPl k (d + 2) hk).2.2 u.1
  have hfin : {T | ¬(u.1.F T).Separable}.Finite := hU.2.1
  have hsep : ∀ β, (u.1.F β).Separable → u.1.local_component_count β k := hU.2.2.2.1
  have H_product_rule : pad_with_N u.1.2 = ∏ i, (Polynomial.X - Polynomial.C (R.y u.valid_frame_to_embedding i)) := R.prod u.valid_frame_to_embedding
  have h_nonzero_conductor : ∀ i, (pad_with_N u.1.2).rootMultiplicity (R.y u.valid_frame_to_embedding i) = 1 := by
    intro i
    have hr : (pad_with_N u.1.2).IsRoot (R.y u.valid_frame_to_embedding i) := by
      rw [H_product_rule, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h1 := (Polynomial.rootMultiplicity_pos u.2.2.ne_zero).2 hr
    have h2 := Polynomial.rootMultiplicity_le_one_of_separable u.2.2 (R.y u.valid_frame_to_embedding i)
    omega
  have root_mult_zero : ∀ β : ℂ, (∀ i, β ≠ R.y u.valid_frame_to_embedding i) → (pad_with_N u.1.2).rootMultiplicity β = 0 := by
    intro β hβ
    apply Polynomial.rootMultiplicity_eq_zero
    rw [H_product_rule, Polynomial.IsRoot, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by simpa [sub_eq_zero] using hβ i
  have bounded_integral_power_and_root : ∀ i, ¬(u.1.F (R.y u.valid_frame_to_embedding i)).Separable := by
    intro i hs
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.valid_frame_to_embedding i)
    have := degree_uniqueness hn (hsep _ hs)
    rw [h_nonzero_conductor i] at hsum
    omega
  have hnon : ∀ β : ℂ, (∀ i, β ≠ R.y u.valid_frame_to_embedding i) → u.1.local_component_count β k := by
    intro β hβ
    by_cases hs : (u.1.F β).Separable
    · exact hsep β hs
    · obtain ⟨n, hn, hsum⟩ := u.2.1 β
      rw [root_mult_zero β hβ] at hsum
      simpa [← hsum] using hn
  have commutator_in_r : ∀ β a b h h', strip_domain_condition u.1 β a b h h' →
      u.1.local_component_count β (Nat.card (Quot fun v w => (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) v = w)) :=
    fun β a b h h' hi => (hO k (d + 2) S u.1 a b h h' β hk hi.1 hi.2.1 hi.2.2).1
  have house_one_le_one_house_function_and_theta_polynomials : ∀ β : ℂ, (∀ i, β ≠ R.y u.valid_frame_to_embedding i) → ∀ a b h h', strip_domain_condition u.1 β a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = 1 := fun β hβ a b h h' hi =>
    perm_eq_id_of_full_fixed_points _ (degree_uniqueness (commutator_in_r β a b h h' hi) (hnon β hβ))
  have v_le_bound_expr : ∀ i, ∃ e : Sym2 (Fin k), ¬e.IsDiag ∧ ∀ a b h h', strip_domain_condition u.1 (R.y u.valid_frame_to_embedding i) a b h h' →
      S.M u.1 a b h' * (S.M u.1 a b h)⁻¹ = rmk_dual e := by
    intro i
    obtain ⟨a, b, h, h', hi⟩ := exists_valid_strip_around_point u.1 hfin (R.y u.valid_frame_to_embedding i)
    obtain ⟨n, hn, hsum⟩ := u.2.1 (R.y u.valid_frame_to_embedding i)
    rw [h_nonzero_conductor i] at hsum
    have hc := degree_uniqueness (commutator_in_r _ a b h h' hi) hn
    obtain ⟨p, q, hpq, hτ⟩ :=
      perm_eq_swap_of_k_minus_one_classes (S.M u.1 a b h' * (S.M u.1 a b h)⁻¹) (by omega)
    refine ⟨s(p, q), by simpa using hpq, fun a₂ b₂ h₂ h₂' hi₂ => ?_⟩
    rw [← monodromy_ratio_independent_of_strip hC hk S u.1 hi hi₂, hτ]
    rfl
  choose ε hdiag hε using v_le_bound_expr
  refine ⟨ε, ⟨hdiag, ?_⟩, bounded_integral_power_and_root, fun a b h v hadm => monodromy_formula_via_sym2 hW hC hk R S u ε bounded_integral_power_and_root hε house_one_le_one_house_function_and_theta_polynomials hfin hadm v⟩
  have opaque_X_property_from_group_data : ∀ᶠ a : ℝ in atTop, ∀ i, |(R.y u.valid_frame_to_embedding i).re| < a ∧ (R.y u.valid_frame_to_embedding i).im < a :=
    eventually_all.2 fun i => (eventually_gt_atTop _).and (eventually_gt_atTop _)
  obtain ⟨a, ⟨hadm, hcyc⟩, cubic_diophantine_bound_for_helper_fn⟩ := ((S.top u.1).and opaque_X_property_from_group_data).exists
  have hM : ∀ v, S.M u.1 (-a) a a v = transport_vertex ε v (involution_of_finset Finset.univ) := by
    intro v
    rw [monodromy_formula_via_sym2 hW hC hk R S u ε bounded_integral_power_and_root hε house_one_le_one_house_function_and_theta_polynomials hfin hadm v]
    congr 2
    ext i
    have := cubic_diophantine_bound_for_helper_fn i
    simp only [braid_monodromy_data.at, Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq, mem_Ioo, iff_true]
    exact ⟨abs_lt.1 this.1, this.2⟩
  have house_pow_le_pow_house : ∀ (n : ℕ) v, transport_vertex ε v (involution_of_finset Finset.univ ^ n) = (S.M u.1 (-a) a a ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simpa using (hW d (Fin k) ε v).2.1
    | succ n ih =>
      intro v
      rw [pow_succ, (((hW d (Fin k) ε v).2.2.2.2 _).1 _).1, ih, ← hM, pow_succ', Perm.mul_apply]
  intro v w
  obtain ⟨n, -, hn⟩ := (hcyc v w).exists_pow_eq'
  exact ⟨n, by rw [house_pow_le_pow_house, hn]⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy
