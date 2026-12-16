import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck008OKc1152 : Span terminate 1152 1176:=spanProof terminate 1152 24 (by decide +kernel)
theorem OysterDeck008OKc1176 : Span terminate 1176 1200:=spanProof terminate 1176 24 (by decide +kernel)
theorem OysterDeck008OKc1200 : Span terminate 1200 1224:=spanProof terminate 1200 24 (by decide +kernel)
theorem OysterDeck008OKc1224 : Span terminate 1224 1248:=spanProof terminate 1224 24 (by decide +kernel)
theorem OysterDeck008OKc1248 : Span terminate 1248 1272:=spanProof terminate 1248 24 (by decide +kernel)
theorem OysterDeck008OKc1272 : Span terminate 1272 1296:=spanProof terminate 1272 24 (by decide +kernel)
theorem OysterDeck008OK : Span terminate 1152 1296:=(spanJoin (spanJoin OysterDeck008OKc1152 (spanJoin OysterDeck008OKc1176 OysterDeck008OKc1200)) (spanJoin OysterDeck008OKc1224 (spanJoin OysterDeck008OKc1248 OysterDeck008OKc1272)))
end K3.Oyster
