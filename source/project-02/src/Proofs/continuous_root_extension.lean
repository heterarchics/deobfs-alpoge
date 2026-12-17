import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Polynomial Equiv Complex Real

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.continuous_root_branches

variable {k d : ℕ}

theorem continuous_pair_to_complex {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)

abbrev core_extension_data (k d : ℕ) : Type := {z : (integral_data k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}

def separable_polynomial_set (k d : ℕ) : Set (integral_data k d × ℂ) := {w | (w.1.F w.2).Separable}

theorem projIcc_reconstruct_point {a b x : ℝ} (hx : x ∈ Icc a b) :
    a + (projIcc 0 1 zero_le_one ((x - a) / (b - a)) : ℝ) * (b - a) = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with hab | hab
  · subst hab; simp; linarith [hx.1, hx.2]
  · have hba : 0 < b - a := sub_pos.2 hab
    rw [projIcc_of_mem _ ⟨div_nonneg (sub_nonneg.2 hx.1) hba.le,
      (div_le_one hba).2 (by linarith [hx.2])⟩]
    field_simp
    ring

theorem root_uniqueness_on_connected (hP : gram_and_fibre_conditions) (hk : 0 < k) {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {c : A → integral_data k d × ℂ} {g₁ g₂ : A → ℂ} (hc : Continuous c)
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hreg : ∀ x, ((c x).1.F (c x).2).Separable)
    (hr₁ : ∀ x, ((c x).1.F (c x).2).IsRoot (g₁ x)) (hr₂ : ∀ x, ((c x).1.F (c x).2).IsRoot (g₂ x))
    {x₀ : A} (h₀ : g₁ x₀ = g₂ x₀) : g₁ = g₂ := by
  have block_to_move_alt := ((hP k d hk).1).isCoveringMap_restrictPreimage
  let G₁ : A → (fun z : core_extension_data k d => z.1.1) ⁻¹' separable_polynomial_set k d :=
    fun x => ⟨⟨(c x, g₁ x), hr₁ x⟩, hreg x⟩
  let G₂ : A → (fun z : core_extension_data k d => z.1.1) ⁻¹' separable_polynomial_set k d :=
    fun x => ⟨⟨(c x, g₂ x), hr₂ x⟩, hreg x⟩
  have hG : G₁ = G₂ := block_to_move_alt.eq_of_comp_eq (((hc.prodMk hg₁).subtype_mk _).subtype_mk _)
    (((hc.prodMk hg₂).subtype_mk _).subtype_mk _) (by funext x; rfl) x₀ (by apply Subtype.ext; apply Subtype.ext; simp [G₁, G₂, h₀])
  funext x
  simpa [G₁, G₂] using congrArg (fun z => z.1.1.2) (congrFun hG x)

theorem continuous_root_uniqueness_on_interval (hP : gram_and_fibre_conditions) (hk : 0 < k) {a b : ℝ} (hab : a ≤ b)
    {c : ℝ → integral_data k d × ℂ} {g₁ g₂ : ℝ → ℂ} (hc : ContinuousOn c (Icc a b))
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hreg : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).Separable)
    (hr₁ : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).IsRoot (g₁ x))
    (hr₂ : ∀ x ∈ Icc a b, ((c x).1.F (c x).2).IsRoot (g₂ x)) (h₀ : g₁ a = g₂ a) : g₁ b = g₂ b := by
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have h := root_uniqueness_on_connected hP hk (A := Icc a b) (c := fun x => c x) (g₁ := fun x => g₁ x)
    (g₂ := fun x => g₂ x) hc.domRestrict hg₁.domRestrict hg₂.domRestrict (fun x => hreg x x.2)
    (fun x => hr₁ x x.2) (fun x => hr₂ x x.2) (x₀ := ⟨a, left_mem_Icc.2 hab⟩) h₀
  exact congrFun h ⟨b, right_mem_Icc.2 hab⟩

theorem continuous_root_extension_from_base (hP : gram_and_fibre_conditions) (hk : 0 < k) {A : Type*}
    [TopologicalSpace A] (H : unitInterval × A → integral_data k d × ℂ) (f : A → ℂ) (hH : Continuous H)
    (hf : Continuous f) (hreg : ∀ z, ((H z).1.F (H z).2).Separable)
    (h₀ : ∀ x, ((H (0, x)).1.F (H (0, x)).2).IsRoot (f x)) :
    ∃ G : unitInterval × A → ℂ, Continuous G ∧ (∀ z, ((H z).1.F (H z).2).IsRoot (G z)) ∧
      ∀ x, G (0, x) = f x := by
  have block_to_move_alt := ((hP k d hk).1).isCoveringMap_restrictPreimage
  let H' : C(unitInterval × A, separable_polynomial_set k d) := ⟨fun z => ⟨H z, hreg z⟩, hH.subtype_mk _⟩
  let f' : C(A, (fun z : core_extension_data k d => z.1.1) ⁻¹' separable_polynomial_set k d) :=
    ⟨fun x => ⟨⟨(H (0, x), f x), h₀ x⟩, hreg _⟩,
      (((hH.comp (continuous_const.prodMk continuous_id)).prodMk hf).subtype_mk _).subtype_mk _⟩
  have H_kernel_characterization : ∀ x, H' (0, x) =
      (separable_polynomial_set k d).restrictPreimage (fun z : core_extension_data k d => z.1.1) (f' x) := fun x => rfl
  let L := block_to_move_alt.liftHomotopy H' f' H_kernel_characterization
  refine ⟨fun z => (L z).1.1.2, ?_, fun z => ?_, fun x => ?_⟩
  · exact continuous_snd.comp (continuous_subtype_val.comp (continuous_subtype_val.comp L.continuous))
  · have e : (L z).1.1.1 = H z :=
      congrArg Subtype.val (congrFun (block_to_move_alt.liftHomotopy_lifts H' f' H_kernel_characterization) z)
    have hr := (L z).1.2
    rw [e] at hr
    exact hr
  · show (L (0, x)).1.1.2 = f x
    rw [show L (0, x) = f' x from block_to_move_alt.liftHomotopy_zero H' f' H_kernel_characterization x]
    rfl

def kth_root_branch (k : ℕ) (m : ℤ) (L : ℂ) : ℂ := exp ((L + 2 * π * I * m) / k)

theorem kth_root_branch_pow_eq_exp (hk : 0 < k) (m : ℤ) (L : ℂ) : kth_root_branch k m L ^ k = exp L := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [kth_root_branch, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hk', Complex.exp_add]
  have : 2 * π * I * m = m * (2 * π * I) := by ring
  rw [this, exp_int_mul_two_pi_mul_I, mul_one]

theorem kth_root_branch_shift (m : ℤ) (L : ℂ) :
    kth_root_branch k m (L - 2 * π * I) = kth_root_branch k (m - 1) L := by
  simp only [kth_root_branch]
  congr 2
  push_cast
  ring

theorem kth_root_branch_injective_mod_k (hk : 0 < k) {m m' : ℤ} {L : ℂ}
    (h : kth_root_branch k m L = kth_root_branch k m' L) : m ≡ m' [ZMOD k] := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [pi_ne_zero, I_ne_zero]
  have h1 : (2 * π * I) * ((m : ℂ) - m') = (2 * π * I) * (n * k) := by
    have := congrArg (· * (k : ℂ)) hn
    simp only [add_mul, div_mul_cancel₀ _ hk'] at this
    linear_combination this
  have h2 : ((m - m' : ℤ) : ℂ) = ((n * k : ℤ) : ℂ) := by
    push_cast
    exact mul_left_cancel₀ hpi h1
  have h3 : m - m' = n * k := by exact_mod_cast h2
  exact Int.modEq_iff_dvd.mpr ⟨-n, by linear_combination -h3⟩

theorem kth_root_branch_continuous (m : ℤ) : Continuous (kth_root_branch k m) := by
  unfold kth_root_branch
  fun_prop

theorem log_neg_lower_half {T : ℂ} (h : T.im < 0) : log (-T) - π * I = log T := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg h]

theorem log_neg_upper_half {T : ℂ} (h : 0 < T.im) : log (-T) - π * I = log T - 2 * π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos h]
  ring

theorem root_norm_lower_bound (hk : 0 < k) {r : ℝ} {t T : ℂ} (ht : t ^ k = T)
    (hT : (|r| + 1) ^ k ≤ ‖T‖) : r < ‖t‖ := by
  have h1 : (|r| + 1) ^ k ≤ ‖t‖ ^ k := by rw [← norm_pow, ht]; exact hT
  have h2 := (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) hk.ne').mp h1
  linarith [le_abs_self r]

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.continuous_root_branches
