import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck007OKc1008 : Span terminate 1008 1032:=spanProof terminate 1008 24 (by decide +kernel)
theorem OysterDeck007OKc1032 : Span terminate 1032 1056:=spanProof terminate 1032 24 (by decide +kernel)
theorem OysterDeck007OKc1056 : Span terminate 1056 1080:=spanProof terminate 1056 24 (by decide +kernel)
theorem OysterDeck007OKc1080 : Span terminate 1080 1104:=spanProof terminate 1080 24 (by decide +kernel)
theorem OysterDeck007OKc1104 : Span terminate 1104 1128:=spanProof terminate 1104 24 (by decide +kernel)
theorem OysterDeck007OKc1128 : Span terminate 1128 1152:=spanProof terminate 1128 24 (by decide +kernel)
theorem OysterDeck007OK : Span terminate 1008 1152:=(spanJoin (spanJoin OysterDeck007OKc1008 (spanJoin OysterDeck007OKc1032 OysterDeck007OKc1056)) (spanJoin OysterDeck007OKc1080 (spanJoin OysterDeck007OKc1104 OysterDeck007OKc1128)))
end K3.Oyster
